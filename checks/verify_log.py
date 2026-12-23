"""Validate the inventory and statement reports from a successful Lean run."""
import argparse
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('log', nargs='?', type=Path, default=root/'checks/replay.log')
parser.add_argument('--index', type=Path, help='Regenerate the Markdown statement index')
args = parser.parse_args()
modules = (root/'lean/modules').read_text().splitlines()
report = (root/'checks/Statements.lean').read_text()
s = args.log.read_text()

def check(test, problem):
    if not test:
        raise ValueError(problem)

inventory = {
    'ConjectureSix': (39, 2546, 1977, 0, 205, 104, 25731)
}
num, count, thms, skipped, num_s, num_d, full = inventory[modules[-1]]
check(len(modules) == len(set(modules)) == num, 'Invalid module inventory')
check(set(modules) == {p.stem for p in (root/'lean').glob('*.lean')}, 'Unknown or missing source')
check(not re.search(r'(?m)(?:^|:\s)(?:error|warning):',s), 'Diagnostic emitted during build')
trace = re.findall(r'^(?:PASS|BUILD) \S+$',s,re.M)
check(trace == [f'{tag} {m}' for m in modules for tag in ('BUILD','PASS')], 'Incorrect compilation sequence')
marker = 'Kernel replay completed. No project axioms.\n'
for msg in ('Lean (version 4.33.1,',f'{num} project modules,',
            f'{count} distinct project constants, {thms} theorem entries, {skipped} compiler-generated unsafe or partial entries excluded by replay',
            f'No references to the excluded declarations or sorryAx from the {count-skipped} remaining entries.',
            f'{count} entries, {skipped} generated partials, {count-skipped} logical entries',
            'All logical declarations and transitive dependencies replayed from an empty kernel environment.',
            'Base environment contains no project declarations.', marker):
    check(s.count(msg)==1,'Missing or duplicate output for '+msg)
omitted = re.findall(r'^Outside replay in .*?: (\S+) ',s,re.M)
check(not omitted and not skipped, 'Unexpected exclusions')
names = re.findall(r'^#check (\S+)$',report,re.M)
defs = re.findall(r'^#print (\S+)$',report,re.M)
check(len(names) == len(set(names)) == num_s and len(defs) == len(set(defs)) == num_d,
      'Statement inventory mismatch')
check(names == re.findall(r'^#print axioms (\S+)$',report,re.M),'Unpaired axiom check')
out = s.split(marker)[1]
expected = {'propext','Classical.choice','Quot.sound'}
closure = re.findall(r'^Full closure size (\d+), axioms \[([^]]*)\]$',s,re.M)
check(len(closure)==1 and int(closure[0][0])==full and set(closure[0][1].split(', '))==expected,
      'Unexpected dependency closure')
check(re.findall(r'^Skip (\S+)$',s,re.M)==omitted,'Exclusion inventories differ')
reports = re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$",out,re.M)
check([n for n,_ in reports]==names,'Incorrect statement order or missing reports')
text = ['# Lean declarations', '', 'The following '+str(num_s)+' theorem types and '+str(num_d)+
        ' definitions come from the Lean printer. Each named theorem uses a subset of the dependencies '+
        '\x60propext\x60, \x60Classical.choice\x60 and \x60Quot.sound\x60. The sources give full proof terms and the defining equations of recursive functions.', '', '## Theorem types','']
for name, deps in reports:
    check(set(deps.split(', '))<=expected,'Unexpected axiom dependencies for '+name)
    block, sep, out = out.partition("'"+name+"' depends on axioms: ["+deps+"]\n")
    check(sep and block.strip().startswith(name),'Missing type for '+name)
    text.extend(['### \x60'+name+'\x60','','~~~text',block.strip(),'~~~',''])
points=[]
for name in defs:
    match = re.search(r'^(?:@\[reducible\] )?(?:(?:noncomputable |protected |private |unsafe |opaque )*)(?:def|abbrev|structure|inductive|class) '+re.escape(name)+r'\b',out,re.M)
    check(match,'Missing definition '+name)
    points.append(match.start())
check(points==sorted(points) and not out[:points[0]].strip(),'Definition order')
text.extend(['## Definitions and structures',''])
for name,a,b in zip(defs,points,points[1:]+[len(out)]):
    text.extend(['### \x60'+name+'\x60','','~~~text',out[a:b].strip(),'~~~',''])
if args.index:
    args.index.write_text('\n'.join(text))
print(f'Checked {num} modules, {count-skipped} project entries, {full} entries including dependencies, {num_s} types and axiom lists, {num_d} definition printouts.')

