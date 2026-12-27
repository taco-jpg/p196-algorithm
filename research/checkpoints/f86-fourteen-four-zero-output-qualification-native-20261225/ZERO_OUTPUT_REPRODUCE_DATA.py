"""Run only the explicit pure DATA checker against the frozen ordered text recipe."""
from pathlib import Path
import importlib.util,json,sys
sys.dont_write_bytecode=True
packet=Path(sys.argv[1]);output=Path(sys.argv[2])
recipe=json.loads((packet/'ZERO_OUTPUT_DATA_INPUT_RECIPE.json').read_text())
files={name:(packet/name).read_bytes().decode('utf-8') for name in recipe['files']}
spec=importlib.util.spec_from_file_location('zero_output_DATA_checker',packet/'ZERO_OUTPUT_AUTHOR_DATA_CHECKER.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)
binding=json.loads(files['BODY_BINDINGS.json']);rows=list(binding['rows'])
for name in binding['excluded_paths']:rows.append({'path':name,**checker.fingerprint(files[name])})
rows.sort(key=lambda r:r['path'])
report=checker.verifyZeroOutput54Gate(files,rows)
output.parent.mkdir(parents=True,exist_ok=True)
output.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':report['status'],'check_count':report['check_count'],'failed':report['failed'],'report':str(output)}))
sys.exit(0 if not report['failed'] else 1)
