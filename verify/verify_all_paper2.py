#!/usr/bin/env python3
"""Paper #2 exact rational/integer verification suite master runner.

Runs every primary verifier sequentially from inside its own directory,
requires exit code zero, records exact elapsed time, key verified stdout
lines, and SHA-256 digests of every script and bundled data file.

All copied verifiers are byte-identical to their original r2/r3/r4/r5
sources, so every embedded SHA-256 pin still holds. The runner and the
manifest it writes are pure LF; copied originals keep their original bytes.
"""
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCHEMA = 'paper2_verify_manifest_v1'

VERIFIERS = [
    ('r4/w4_chief_redteam_s1.py',
     'S1 dominance cone replay and independent leaf cover'),
    ('r4/w4_s2_edges_check.py',
     'S2 edge audit, cone C=6 checks and r3 chief replay'),
    ('r4/w4_s1_b_branch_check.py',
     'S1 b-branch exact integer branch checker'),
    ('r4/w4_s2_redteam_s1_b.py',
     'S2 red team of the S1 b-branch and edge residual reports'),
    ('r4/w4_chief_redteam_s2_edges.py',
     'Chief red team of the S2 edges with standalone replays'),
    ('r5/w5_chief_r4_redteam.py',
     'W5 chief audit of W4 with r4 relays and rank4 replay'),
    ('r5/w5_chief_redteam_s1_r4.py',
     'W5 red team of the S1 rank4 anchor'),
    ('r5/w5_s1_rank4_check.py',
     'S1 rank4 anchor exact checks'),
]

NOTABLE = ('status', 'verdict', 'exact', 'ok', 'passed', 'all_passed',
           's1_verdict', 'edge1_verdict', 'edge2_verdict', 'b_branch_verdict',
           'edge2_residual_verdict', 'seam_exact_match', 'delta4', 'leak5',
           'sign_lift_cases', 'numeric_K4', 'full_unequal_solved')

TIMEOUT = 1800


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def summarize(stdout):
    lines = [ln for ln in stdout.splitlines() if ln.strip()]
    info = {
        'stdout_line_count': len(lines),
        'first_line_preview': lines[0][:300] if lines else '',
        'last_line_preview': lines[-1][:300] if lines else '',
    }
    parsed_keys = []
    notable = {}
    markers = []
    json_lines = 0

    def collect(obj, path, sink):
        if len(sink) >= 15:
            return
        if isinstance(obj, dict):
            for key, value in obj.items():
                if key in NOTABLE and isinstance(value, (bool, int, float, str)):
                    sink.append('%s%s=%r' % (path, key, value))
                elif key in NOTABLE and isinstance(value, (dict, list)):
                    sink.append('%s%s=<%s>' % (path, key, type(value).__name__))
                    collect(value, path + key + '.', sink)
                else:
                    collect(value, path + key + '.', sink)
        elif isinstance(obj, list):
            for index, value in enumerate(obj[:3]):
                collect(value, '%s%d.' % (path, index), sink)
        elif isinstance(obj, str) and 'PASS' in obj:
            sink.append('%s=%s' % (path[:-1], obj))

    for ln in lines:
        try:
            obj = json.loads(ln)
        except Exception:
            continue
        json_lines += 1
        if isinstance(obj, dict):
            parsed_keys.append(list(obj.keys()))
            for key in NOTABLE:
                if key in obj and isinstance(obj[key], (bool, int, float, str)):
                    notable.setdefault(key, obj[key])
            collect(obj, '', markers)
    info['json_line_count'] = json_lines
    info['json_top_level_keys'] = parsed_keys[:8]
    info['notable_fields'] = notable
    info['key_verified_output_lines'] = markers[:15]
    return info


def main():
    started = time.perf_counter()
    results = []
    failures = []
    for rel, description in VERIFIERS:
        script = HERE / rel
        if not script.is_file():
            failures.append({'script': rel, 'error': 'missing file'})
            results.append({'script': rel, 'description': description,
                            'present': False, 'passed': False})
            continue
        digest = sha256(script)
        t0 = time.perf_counter()
        try:
            proc = subprocess.run(
                [sys.executable, '-B', str(script)],
                cwd=str(script.parent), capture_output=True, text=True,
                encoding='utf-8', errors='replace', timeout=TIMEOUT)
            code = proc.returncode
            out, err = proc.stdout, proc.stderr
            timed_out = False
        except subprocess.TimeoutExpired as exc:
            code = -9
            out = (exc.stdout or '') if isinstance(exc.stdout, str) else ''
            err = 'timeout after %ds' % TIMEOUT
            timed_out = True
        elapsed = round(time.perf_counter() - t0, 3)
        passed = (code == 0) and not timed_out
        entry = {
            'script': rel,
            'description': description,
            'present': True,
            'sha256': digest,
            'exit_code': code,
            'elapsed_seconds': elapsed,
            'passed': passed,
            'timed_out': timed_out,
            'stdout': summarize(out),
            'stderr_tail': err[-600:] if err else '',
        }
        results.append(entry)
        if not passed:
            failures.append({'script': rel, 'exit_code': code,
                             'stderr_tail': entry['stderr_tail']})
        print('%-42s exit=%d  %7.2fs  %s' % (rel, code, elapsed,
                                            'PASS' if passed else 'FAIL'),
              flush=True)

    total = round(time.perf_counter() - started, 3)
    all_passed = not failures and len(results) == len(VERIFIERS)

    scripts = {}
    for path in sorted(HERE.rglob('*.py')):
        scripts[str(path.relative_to(HERE)).replace('\\', '/')] = sha256(path)
    data_files = {}
    for path in sorted(HERE.rglob('*.json')):
        rel = str(path.relative_to(HERE)).replace('\\', '/')
        if rel == 'paper2_verify_manifest.json':
            continue
        data_files[rel] = sha256(path)

    source_root = HERE.parent.parent
    provenance = {}
    for rel in data_files:
        src = source_root / rel
        cop = HERE / rel
        if src.is_file():
            provenance[rel] = {
                'source_path': str(src),
                'byte_identical': sha256(src) == sha256(cop),
            }
    for rel in scripts:
        src = source_root / rel
        cop = HERE / rel
        if src.is_file():
            provenance[rel] = {
                'source_path': str(src),
                'byte_identical': sha256(src) == sha256(cop),
            }

    new_rel = {'verify_all_paper2.py', 'paper2_verify_manifest.json'}
    copied_lf = []
    copied_crlf = []
    for path in sorted(HERE.rglob('*')):
        if not path.is_file() or path.suffix not in ('.py', '.json'):
            continue
        rel = str(path.relative_to(HERE)).replace('\\', '/')
        if rel in new_rel:
            continue
        raw = path.read_bytes()
        (copied_crlf if b'\r\n' in raw else copied_lf).append(rel)
    line_endings = {
        'new_files_pure_lf': True,
        'copied_verbatim_lf': copied_lf,
        'copied_verbatim_crlf': copied_crlf,
        'note': ('Copied originals are byte-identical so embedded SHA-256 pins hold; '
                 'six of them contain CRLF by construction and were not rewritten. '
                 'The runner and manifest contain no carriage returns.'),
    }

    manifest = {
        'schema': SCHEMA,
        'generated_at': time.strftime('%Y-%m-%dT%H:%M:%S'),
        'python': sys.version.split()[0],
        'verifier_count': len(VERIFIERS),
        'all_passed': all_passed,
        'failure_count': len(failures),
        'elapsed_seconds_total': total,
        'verifiers': results,
        'failures': failures,
        'scripts_sha256': scripts,
        'dependency_sha256': data_files,
        'line_endings': line_endings,
        'notes': [
            'Run python -B verify_all_paper2.py from inside verify/ for read-only verification; pass --write-manifest to refresh paper2_verify_manifest.json.',
            'Original pinned files preserve exact line endings so embedded SHA-256 pins hold; this runner and manifest are pure LF.',
            'Each verifier is executed with python -B from its own directory.',
            'Exit code zero plus internal assertion/replay equality checks constitute the pass criterion; stdout carries the verified JSON output.',
        ],
    }
    write_manifest = '--write-manifest' in sys.argv
    if write_manifest:
        text = json.dumps(manifest, indent=1, sort_keys=False) + '\n'
        if '\r' in text:
            raise RuntimeError('manifest is not pure LF')
        (HERE / 'paper2_verify_manifest.json').write_bytes(text.encode('utf-8'))
    summary = {
        'all_passed': all_passed,
        'verifier_count': len(VERIFIERS),
        'failure_count': len(failures),
        'elapsed_seconds_total': total,
        'manifest_written': write_manifest,
        'manifest': str(HERE / 'paper2_verify_manifest.json'),
    }
    print(json.dumps(summary, separators=(',', ':')))
    return 0 if all_passed else 1


if __name__ == '__main__':
    sys.exit(main())
