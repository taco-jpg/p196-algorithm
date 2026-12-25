"""Prepare literal SQL on an empty schema; never import the discovery driver."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,sqlite3
R=Path(__file__).resolve().parent
p=R/'discover_backward_zero.py';tree=ast.parse(p.read_text())
schema=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign)
 and any(isinstance(t,ast.Name) and t.id=='SCHEMA' for t in n.targets))
db=sqlite3.connect(':memory:');db.executescript(schema);statements=[]
for call in ast.walk(tree):
 if isinstance(call,ast.Call) and isinstance(call.func,ast.Attribute) and call.func.attr in ('execute','executemany'):
  if call.args and isinstance(call.args[0],ast.Constant) and isinstance(call.args[0].value,str):
   sql=call.args[0].value
   db.execute('EXPLAIN '+sql,(None,)*sql.count('?')).fetchall();statements.append(sql)
db.close()
physical=[n.func.attr for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute)
 and isinstance(n.func.value,ast.Name) and n.func.value.id=='physical']
assert physical==['nexts']
pins=json.loads((R/'pins.json').read_text());assert pins['preparation_hold'] is True
assert pins['driver_sha256']==hashlib.sha256(p.read_bytes()).hexdigest()
assert not (R/'result').exists()
record={'status':'SOURCE_AST_AND_EMPTY_SQL_PREPARATION_PASS_EXECUTION_HELD','at_utc':datetime.now(timezone.utc).isoformat(),
 'driver_sha256':pins['driver_sha256'],'pins_sha256':hashlib.sha256((R/'pins.json').read_bytes()).hexdigest(),
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'literal_sql_statements_prepared':len(statements),
 'original_physical_call_sites':physical,'driver_imported':False,'physical_evaluations':0,'terminal_vectors_read':0,
 'native_processes':0,'qualification':'Syntax/SQL preparation only; no discovery, mathematical replay or Lean acceptance.'}
out=R/'source_structure_preflight.json';out.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps({'receipt':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'record':record}))
