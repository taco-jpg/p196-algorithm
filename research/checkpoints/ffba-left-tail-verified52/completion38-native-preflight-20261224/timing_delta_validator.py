import ast,hashlib,json,pathlib,re,yaml
base=pathlib.Path("/workspace/scratch/ffba608bf883/p196-runtime/root38")
old=base/"checkout";new=base/"timing_revision"
prefix="research/checkpoints/ffba-left-tail-verified52/completion38-hosted-20261224"
oldsha="c44897f8a27c8e270d7b56dcb47c5b7cdb8ff3c575ffbf795b79ec83f3b88ffa"
newsha="87f6bbaab19317d6de795c4b2fdff074fa9bee00732c455942ab5885205588ee"
a=(old/prefix/"control_manifest.json").read_bytes();b=(new/"control_manifest.json").read_bytes()
assert hashlib.sha256(a).hexdigest()==oldsha and hashlib.sha256(b).hexdigest()==newsha
ma,mb=json.loads(a),json.loads(b);changed=[]
for x,y in zip(ma["files"],mb["files"]):
    if x!=y:changed.append((x,y))
assert len(changed)==1 and changed[0][0]["path"]==prefix+"/workflow_template.yml.txt"
t=(new/"workflow_template.yml.txt").read_bytes()
assert hashlib.sha256(t).hexdigest()==changed[0][1]["sha256"] and len(t)==changed[0][1]["bytes"]
ma["files"]=mb["files"];assert ma==mb
wa=(old/".github/workflows/ffba-completion38.yml").read_text();wb=(new/"workflow.yml").read_text()
assert hashlib.sha256(wb.encode()).hexdigest()=="c1307a9f2b347b95559681b495b9b672ed07db6401f1d25476a9a6f4bf0c2018"
ya,yb=yaml.safe_load(wa),yaml.safe_load(wb.replace(newsha,oldsha))
steps=ya["jobs"]["restore-and-check"]["steps"]
steps[0]["timeout-minutes"]=10;steps[6]["timeout-minutes"]=190;steps[8]["timeout-minutes"]=15
assert ya==yb
job=yb["jobs"]["restore-and-check"];budgets=[x["timeout-minutes"] for x in job["steps"]]
assert budgets==[10,5,20,10,70,10,190,20,15] and sum(budgets)==350 and job["timeout-minutes"]==360
pa=re.findall(r"(?ms)^          python3 - <<'PY'\n(.*?)^          PY$",wa)
pb=re.findall(r"(?ms)^          python3 - <<'PY'\n(.*?)^          PY$",wb.replace(newsha,oldsha))
assert pa==pb and len(pa)==4
report={"schema":"p196-completion38-timing-only-operational-delta/v1","status":"PASS_NATIVE_EXACT_TIMING_DELTA","changed_execution_inputs":["workflow_template.yml.txt"],"control_manifest_sha256":newsha,"workflow_sha256":hashlib.sha256(wb.encode()).hexdigest(),"step_budgets_minutes":budgets,"sum_step_budgets_minutes":350,"job_budget_minutes":360,"overhead_reserve_minutes":10,"all4_python_blocks_unchanged":True,"all_other113_execution_inputs_unchanged":True,"accepted_proof_calls":0,"compiler_calls":0,"checker_calls":0,"intake_calls":0,"source_changes":0,"prior_native431_preflight_adopted_without_rerun":True}
(base/"timing_delta_receipt.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
print(json.dumps(report))
