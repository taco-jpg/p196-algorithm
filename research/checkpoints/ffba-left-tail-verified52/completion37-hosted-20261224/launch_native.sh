#!/usr/bin/env bash
set -Eeuo pipefail
umask 077
CHECKOUT='/tmp/p196-completion37-native-checkout'
PACKET='/tmp/p196-completion37-native-checkout/research/checkpoints/ffba-left-tail-verified52/completion37-hosted-20261224'
SOURCE='/tmp/p196-completion37-native-checkout/research/checkpoints/ffba-left-tail-verified52/completion37-source-20261224'
WORK='/dev/shm/p196-exact506-completion37'
RECORDS='/tmp/p196-completion37-native-execution'
test ! -e "$WORK"
mkdir "$RECORDS"
stage='preflight'
finish() {
  result=$?
  trap - EXIT
  set +e
  python3 - "$CHECKOUT" "$PACKET" "$SOURCE" "$WORK" "$RECORDS" "$stage" "$result" <<'P196_NATIVE_RECORD'
import hashlib,json,pathlib,shutil,sys
checkout,packet,source,work,records=map(pathlib.Path,sys.argv[1:6])
stage,code=sys.argv[6],int(sys.argv[7])
preserved=records/"launch_context"
preserved.mkdir(exist_ok=True)
members=[
 (packet/"completion37_runner.py","completion37_runner.py"),
 (packet/"validate_native.py","validate_native.py"),
 (packet/"native_launch.json","native_launch.json"),
 (packet/"launch_native.sh","launch_native.sh"),
 (packet/"control_manifest.json","control_manifest.json"),
 (packet/"source_tree_binding.json","source_tree_binding.json"),
 (packet/"source_interface_review.json","source_interface_review.json"),
 (packet/"intake_independent_review.json","intake_independent_review.json"),
 (source/"manifest.json","source_manifest.json"),(source/"registry.json","registry.json")]
files=[]
for src,name in members:
 if src.is_file():
  raw=src.read_bytes()
  (preserved/name).write_bytes(raw)
  files.append({"path":name,"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)})
observed={name:(work/name).is_file() for name in ["prepare_status.json","plan.json","new_target_gate/receipt.json"]}
receipt={"schema":"p196-completion37-native-launch-result/v1","execution_context":"LOCAL_NATIVE_PINNED_RESTORED_RUNTIME",
 "status":"COMMANDS_FINISHED" if code==0 and stage=="complete" else "FAILED_OR_INTERRUPTED_NOT_ACCEPTED",
 "stage":stage,"exit_code":code,"work":str(work),"records":str(records),
 "gate_receipt":str(work/"new_target_gate/receipt.json"),"observed_files":observed,
 "preserved_launch_context":files,"full_work_directory_retained":True,"no_cleanup_performed":True,
 "accepted_proof_reexecution_requested":False,"runtime_or_checker_builds":0,"remote_calls":0,"p196_decided":False}
(records/"launch_result.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
print(json.dumps(receipt),flush=True)
P196_NATIVE_RECORD
  exit "$result"
}
trap finish EXIT
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS=1
export KERNEL_REPLAY_JOBS=1
export KERNEL_REPLAY_BATCH_SIZE=1
export PATH='/dev/shm/p196-native-runtime36/lean4/bin':"$PATH"
sha256sum --check --strict <<'P196_NATIVE_PINS'
b1191492039dda610436c65f4592f32867968f460c69de5f991fca3e0ba48c3f  /tmp/p196-completion37-native-checkout/research/checkpoints/ffba-left-tail-verified52/completion37-hosted-20261224/completion37_runner.py
f7803ed63dae7794b8374384c6b3c62c9661f783f4567fd5a381d52991c3d0ce  /tmp/p196-completion37-native-checkout/research/checkpoints/ffba-left-tail-verified52/completion37-hosted-20261224/validate_native.py
03911d4f440a54bbd556e42a37b110410f9cb0f2aea2a02ccc1f67d6abf9d7e5  /tmp/p196-completion37-native-checkout/research/checkpoints/ffba-left-tail-verified52/completion37-hosted-20261224/control_manifest.json
P196_NATIVE_PINS
python3 "$PACKET/validate_native.py" --checkout "$CHECKOUT" --output "$RECORDS/static_validation.json" 2>&1 | tee "$RECORDS/static_validation.log"
stage='prepare'
python3 "$PACKET/completion37_runner.py" prepare \
  --prior-artifact '/dev/shm/p196-preserved-original36/P196_Completion36_Original_51818078399.zip' \
  --target-package "$SOURCE" --work "$WORK" \
  --lean '/dev/shm/p196-native-runtime36/lean4/bin/lean' \
  --checker '/dev/shm/p196-native-runtime36/checker/.lake/build/bin/lean4checker' 2>&1 | tee "$RECORDS/prepare.log"
plan_sha="$(python3 - "$WORK/plan.json" <<'P196_NATIVE_PLAN'
import hashlib,pathlib,sys
print(hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest())
P196_NATIVE_PLAN
)"
printf '%s\n' "$plan_sha" > "$RECORDS/plan.sha256"
stage='targets'
python3 "$PACKET/completion37_runner.py" targets --work "$WORK" --plan-sha256 "$plan_sha" 2>&1 | tee "$RECORDS/targets.log"
stage='complete'
