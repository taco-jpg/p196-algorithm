from pathlib import Path
import argparse, base64, hashlib, json, os, time

def pin(raw):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def file_pin(path):
 before=path.stat();h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(before.st_size).encode()+b"\0");n=0
 with path.open("rb") as f:
  while True:
   raw=f.read(1048576)
   if not raw:break
   n+=len(raw);h.update(raw);g.update(raw)
 after=path.stat()
 assert n==before.st_size and (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns)==(after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns)
 return {"git_blob":g.hexdigest(),"bytes":n,"sha256":h.hexdigest()}

def save(path,value):
 raw=(json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
 with path.open("xb") as f:f.write(raw)
 assert path.read_bytes()==raw
 return pin(raw)

def main():
 ap=argparse.ArgumentParser()
 ap.add_argument("--control",required=True);ap.add_argument("--original-dir",required=True)
 ap.add_argument("--output-dir",required=True);ap.add_argument("--renderer",required=True)
 ap.add_argument("--transport-evidence",required=True)
 args=ap.parse_args()
 control_path=Path(args.control).resolve();control=json.loads(control_path.read_bytes())
 assert control["schema"]=="p196.n50-free-center-head8.data-derivation-control.v1"
 assert control["status"]=="AUTHORIZED_DATA_COPY_TRANSFORM_ONCE" and control["mode"]=="DATA_ONLY"
 assert control["maximum_encoder_calls"]==control["maximum_solver_calls"]==control["maximum_native_proof_calls"]==control["maximum_map_calls"]==0
 assert file_pin(Path(__file__).resolve())==control["adapter_pin"]
 descriptor_path=control_path.parent/"INPUT_DESCRIPTOR.json"
 descriptor=json.loads(descriptor_path.read_bytes())
 assert file_pin(descriptor_path)==control["input_descriptor_pin"]
 assert descriptor["mode"]=="DATA_ONLY" and descriptor["solver_calls"]==descriptor["encoder_calls"]==descriptor["native_proof_calls"]==descriptor["map_calls"]==0
 assert descriptor["attempt_id"]==control["attempt_id"]=="n50-u0-three-lap-free-center-head8-inputs-original01"
 fixed=descriptor["fixed"]
 original=Path(args.original_dir).resolve();out=Path(args.output_dir).resolve()
 out.mkdir(parents=True,exist_ok=False)
 for key,name in fixed["input_names"].items():
  assert Path(name).name==name and (original/name).is_file() and not (original/name).is_symlink()
  assert file_pin(original/name)==fixed["input_pins"][key]
 transport_dir=Path(args.transport_evidence).resolve()
 staging_raw=(transport_dir/"PARENT_INPUT_STAGING.json").read_bytes();staging=json.loads(staging_raw)
 assert staging["schema"]=="p196.n50-free-center-head8.parent-input-staging.v1"
 assert staging["status"]=="VERIFIED_EXACT_HEAD6_PARENT_INPUTS"
 assert staging["solver_calls"]==staging["encoder_calls"]==staging["map_calls"]==staging["native_proof_calls"]==0
 assert staging["descriptor_pin"]==control["input_descriptor_pin"]
 assert staging["transport_source_pin"]==descriptor["input_transport"]["pin"]
 assert staging["binding"]==descriptor["derived_input_artifact"]
 assert staging["staged_input_pins"]==fixed["input_pins"]
 assert staging["parent_derivation_pin"]==fixed["input_pins"]["derivation"]
 assert staging["parent_cnf_pin"]==fixed["input_pins"]["cnf"]
 assert staging["parent_archive_downloads"]==1 and staging["original_archive_downloads"]==0
 assert staging["metadata_pin"]==file_pin(transport_dir/"PARENT_ARTIFACT_METADATA.json")
 transport_raw=(transport_dir/"INPUT_TRANSPORT.json").read_bytes();transport=json.loads(transport_raw)
 assert transport["status"]=="VERIFIED_EXACT_PREPARATION_ARTIFACT" and transport["solver_calls"]==transport["encoder_calls"]==0
 assert transport["descriptor_pin"]==fixed["prerequisites"]["original_artifact_view"]
 assert transport["transport_source_pin"]==fixed["prerequisites"]["input_transport"]
 assert transport["binding"]==fixed["preparation_artifact"]
 assert transport["metadata_pin"]==file_pin(transport_dir/"ARTIFACT_METADATA.json")
 parent_raw=(original/fixed["input_names"]["derivation"]).read_bytes();parent=json.loads(parent_raw)
 assert pin(parent_raw)==fixed["input_pins"]["derivation"]==control["parent_derivation_pin"]
 assert parent["schema"]=="p196.n50-free-center-head6.derivation.v1" and parent["status"]=="EXACT_ORIGINAL_PREFIX_PLUS_HEAD5"
 assert parent["cnf_pin"]==fixed["input_pins"]["cnf"] and parent["preparation_pin"]==fixed["input_pins"]["preparation"]
 assert parent["original_cnf_pin"]==fixed["original_input_pins"]["cnf"]
 assert parent["original_prefix_cnf_pin"]==fixed["original_prefix_cnf_pin"]
 assert parent["original_preparation_artifact"]==fixed["preparation_artifact"]
 assert parent["original_transport_receipt_pin"]==pin(transport_raw)
 assert parent["original_artifact_metadata_pin"]==file_pin(transport_dir/"ARTIFACT_METADATA.json")
 assert parent["retained_files"]=={name:fixed["input_pins"][key] for key,name in fixed["input_names"].items() if key!="derivation"}
 assert (parent["variables"],parent["clauses"],parent["literals"])==(310572,1066741,2847243)
 assert parent["center_filter"] is None and parent["intermediate_distinct_required"] is False
 assert parent["positive_filters"]==[{"state_time":25,"coefficient_index":0,"value":6}]
 assert parent["added_nodes"]==parent["added_variables"]==parent["encoder_calls"]==parent["map_calls"]==parent["solver_calls"]==parent["native_proof_calls"]==0
 prep_raw=(original/fixed["input_names"]["preparation"]).read_bytes()
 prep=json.loads(prep_raw);z=prep["generated_instance"]
 assert pin(prep_raw)==fixed["input_pins"]["preparation"]
 assert prep["selected_call"]=={"n":50,"u":0,"laps":3,"selectMassThreeCycle":False}
 assert z["variables"]==310572 and z["clauses"]==1068431 and z["literal_count"]==2848933
 assert z["original_prefix_cnf_pin"]==fixed["original_prefix_cnf_pin"]==control["original_prefix_cnf_pin"]
 prefix=fixed["original_prefix"]
 assert prefix=={"variables":310572,"clauses":1066736,"nodes":310446}
 assert z["centerApplication"]["originalPrefix"]==prefix
 assert z["hard_final_equality"] is True
 assert z["checkpoints"]==[0,80,160,240]
 states=z["stateRows"];halves=z["lapHalves"];widths=[50,49,49,50]
 assert len(states)==241 and len(halves)==4 and len(z["stageMeta"])==240
 for t,row in enumerate(states):
  assert len(row)==widths[t%4] and row==list(reversed(row))
  for bits in row:
   assert len(bits)==5 and all(type(v) is int and 0<abs(v)<=310572 for v in bits)
 for k,half in enumerate(halves):
  assert len(half)==25 and states[80*k]==half+list(reversed(half))
 assert z["initialHalf"]==halves[0]==fixed["initialHalf"]
 for t,stage in enumerate(z["stageMeta"]):
  assert stage["t"]==t and stage["width"]==len(states[t+1])
  assert 0<stage["variables"]<=310572 and 0<stage["clauses"]<=1066486
 assert z["stageMeta"][-1]=={"t":239,"width":50,"variables":310572,"clauses":1066486}
 original_head=z["head_binding"]
 assert original_head==fixed["head_binding"]==parent["head_binding"] and original_head["signed_bits"]==states[25][0]
 assert original_head=={"state_time":25,"row_width":49,"coefficient_index":0,"value":6,"bit_values_little_endian":[0,1,1,0,0],"signed_bits":[32060,32063,32068,32073,-32076]}
 old_units=[[lit if bit else -lit] for lit,bit in zip(original_head["signed_bits"],original_head["bit_values_little_endian"])]
 assert old_units==[[-32060],[32063],[32068],[-32073],[32076]]
 assert parent["application_clauses"]==fixed["application_clauses"]==old_units
 original_suffix=z["application_clauses"]
 assert len(original_suffix)==1695 and original_suffix[-5:]==old_units and all(len(c)==1 for c in original_suffix)
 head={**original_head,"value":8,"bit_values_little_endian":[0,0,0,1,0]}
 assert head==control["head_binding"]
 units=[[lit if bit else -lit] for lit,bit in zip(head["signed_bits"],head["bit_values_little_endian"])]
 assert units==[[-32060],[-32063],[-32068],[32073],[32076]]==control["application_clauses"]
 suffix=old_units
 initial=z["original_initial_clauses"];closure=z["original_return_clauses"]
 assert len(initial)==76 and len(closure)==250
 reconstructed_return=[]
 for row0,row3 in zip(halves[0],halves[3]):
  for a,b in zip(row0,row3):reconstructed_return.extend([[-a,b],[a,-b]])
 assert reconstructed_return==closure
 assert z["stageMeta"][-1]["clauses"]+len(closure)==prefix["clauses"]
 target=out/"instance.cnf";source=original/fixed["input_names"]["cnf"]
 prefix_header=b"p cnf 310572 1066736\n";target_header=b"p cnf 310572 1066741\n"
 hp=hashlib.sha256(prefix_header)
 gp=hashlib.sha1(b"blob "+str(fixed["original_prefix_cnf_pin"]["bytes"]).encode()+b"\0"+prefix_header)
 prefix_bytes=len(prefix_header);old_hist={};new_hist={};old_lits=0;new_lits=0;maximum=0;count=0
 with source.open("rb") as fi,target.open("xb") as fo:
  assert fi.readline()==b"p cnf 310572 1066741\n";fo.write(target_header)
  for i,raw in enumerate(fi):
   assert raw.endswith(b" 0\n")
   bits=[int(v) for v in raw.split()];assert bits[-1]==0 and all(v!=0 for v in bits[:-1])
   length=len(bits)-1;old_hist[str(length)]=old_hist.get(str(length),0)+1;old_lits+=length
   maximum=max(maximum,max(map(abs,bits[:-1]),default=0));count+=1
   if i<prefix["clauses"]:
    hp.update(raw);gp.update(raw);prefix_bytes+=len(raw);fo.write(raw)
    new_hist[str(length)]=new_hist.get(str(length),0)+1;new_lits+=length
    if i<len(initial):assert raw==(" ".join(map(str,initial[i]))+" 0\n").encode()
    if i>=1066486:assert raw==(" ".join(map(str,closure[i-1066486]))+" 0\n").encode()
   else:
    assert i-prefix["clauses"]<len(suffix)
    assert raw==(" ".join(map(str,suffix[i-prefix["clauses"]]))+" 0\n").encode()
  for unit in units:
   fo.write((" ".join(map(str,unit))+" 0\n").encode())
   new_hist["1"]=new_hist.get("1",0)+1;new_lits+=1
 assert count==1066741 and old_lits==2847243 and maximum==310572
 assert old_hist==parent["clause_length_histogram"]=={"1":486,"2":352008,"3":714247}
 original_prefix_pin={"git_blob":gp.hexdigest(),"bytes":prefix_bytes,"sha256":hp.hexdigest()}
 assert original_prefix_pin==fixed["original_prefix_cnf_pin"]
 cnf_pin=file_pin(target)
 assert cnf_pin["bytes"]==22554751 and new_hist=={"1":486,"2":352008,"3":714247} and new_lits==2847243
 assert sum(new_hist.values())==1066741
 rb_sha=hashlib.sha256(prefix_header)
 rb_git=hashlib.sha1(b"blob "+str(fixed["original_prefix_cnf_pin"]["bytes"]).encode()+b"\0"+prefix_header)
 rb_bytes=len(prefix_header);rb_hist={};rb_lits=0;rb_count=0;rb_max=0
 with target.open("rb") as check:
  assert check.readline()==target_header
  for i,raw in enumerate(check):
   assert raw.endswith(b" 0\n")
   terms=[int(v) for v in raw.split()]
   assert terms[-1]==0 and all(v!=0 for v in terms[:-1])
   length=len(terms)-1;rb_hist[str(length)]=rb_hist.get(str(length),0)+1
   rb_lits+=length;rb_count+=1;rb_max=max(rb_max,max(map(abs,terms[:-1]),default=0))
   if i<prefix["clauses"]:
    rb_sha.update(raw);rb_git.update(raw);rb_bytes+=len(raw)
    if i<len(initial):assert raw==(" ".join(map(str,initial[i]))+" 0\n").encode()
    if i>=1066486:assert raw==(" ".join(map(str,closure[i-1066486]))+" 0\n").encode()
   else:
    assert i-prefix["clauses"]<len(units)
    assert raw==(" ".join(map(str,units[i-prefix["clauses"]]))+" 0\n").encode()
 readback_prefix={"git_blob":rb_git.hexdigest(),"bytes":rb_bytes,"sha256":rb_sha.hexdigest()}
 assert readback_prefix==original_prefix_pin
 assert rb_count==1066741 and rb_lits==2847243 and rb_max==310572 and rb_hist==new_hist
 assert file_pin(target)==cnf_pin
 readback={"status":"EXACT_ORIGINAL_PREFIX_PLUS_HEAD8_READBACK","cnf_pin":cnf_pin,
  "original_prefix_cnf_pin":readback_prefix,"clauses":rb_count,"literals":rb_lits,
  "maximum_variable":rb_max,"clause_length_histogram":rb_hist,"head_units":units,
  "initial_clauses_verified":76,"hard_return_clauses_verified":250,"all_state_count":241}
 target.chmod(0o444)
 renderer=Path(args.renderer).resolve();assert file_pin(renderer)==control["renderer_pin"]
 retained={"instance.cnf":cnf_pin}
 for key,name in fixed["input_names"].items():
  if key in ("cnf","derivation"):continue
  raw=renderer.read_bytes() if key=="renderer" else (original/name).read_bytes()
  want=control["renderer_pin"] if key=="renderer" else fixed["input_pins"][key]
  assert pin(raw)==want
  with (out/name).open("xb") as f:f.write(raw)
  assert file_pin(out/name)==want;(out/name).chmod(0o444);retained[name]=want
 with (out/"PARENT_DERIVATION.json").open("xb") as f:f.write(parent_raw)
 assert file_pin(out/"PARENT_DERIVATION.json")==fixed["input_pins"]["derivation"]
 (out/"PARENT_DERIVATION.json").chmod(0o444);retained["PARENT_DERIVATION.json"]=pin(parent_raw)
 derivation={
  "schema":"p196.n50-free-center-head8.derivation.v1","status":"EXACT_ORIGINAL_PREFIX_PLUS_HEAD5",
  "original_cnf_pin":parent["original_cnf_pin"],"original_prefix_cnf_pin":original_prefix_pin,
  "parent_cnf_pin":fixed["input_pins"]["cnf"],"parent_derivation_pin":pin(parent_raw),
  "parent_preparation_artifact":descriptor["derived_input_artifact"],
  "parent_staging_receipt_pin":pin(staging_raw),
  "parent_artifact_metadata_pin":file_pin(transport_dir/"PARENT_ARTIFACT_METADATA.json"),
  "parent_input_descriptor_pin":control["input_descriptor_pin"],
  "original_input_descriptor_pin":parent["input_descriptor_pin"],
  "parent_head_binding":original_head,"replaced_head_clause_count":5,
  "this_derivation_removed_center_clause_count":0,"independent_readback":readback,
  "cnf_pin":cnf_pin,"preparation_pin":fixed["input_pins"]["preparation"],
  "application_clauses":units,"variables":310572,"clauses":1066741,"literals":new_lits,
  "clause_length_histogram":new_hist,"all_state_count":241,"checkpoint_count":4,"original_flag_count":240,
  "signed_state_checkpoint_joins_verified":True,"whole_original_prefix_verified":True,
  "original_hard_return_verified":True,"original_hard_return_clause_count":250,"original_initial_clause_count":76,
  "removed_center_clause_count":1690,"added_variables":0,"added_nodes":0,
  "encoder_calls":0,"solver_calls":0,"native_proof_calls":0,"map_calls":0,"center_filter":None,
  "positive_filters":[{"state_time":25,"coefficient_index":0,"value":8}],
  "intermediate_distinct_required":False,"head_binding":head,
  "original_preparation_artifact":fixed["preparation_artifact"],
  "original_transport_receipt_pin":pin(transport_raw),
  "original_artifact_metadata_pin":file_pin(transport_dir/"ARTIFACT_METADATA.json"),
  "input_descriptor_pin":control["input_descriptor_pin"],"control_pin":file_pin(control_path),
  "adapter_pin":file_pin(Path(__file__).resolve()),"renderer_pin":control["renderer_pin"],
  "retained_files":retained,"source_metadata_modified":False,
  "qualification":"Exact byte derivation and signed metadata joins only. No candidate, scalar orbit execution, solver result or Lean theorem is claimed."
 }
 dp=save(out/"DERIVATION.json",derivation)
 result={"schema":"p196.n50-free-center-head8.input-copy-result.v1","status":"DERIVED_EXACT_INPUTS_NO_SOLVER",
  "derivation_pin":dp,"cnf_pin":cnf_pin,"files":{**retained,"DERIVATION.json":dp},
  "encoder_calls":0,"solver_calls":0,"native_proof_calls":0,"map_calls":0}
 save(out/"RESULT.json",result)
 for name in ("DERIVATION.json","RESULT.json","PARENT_DERIVATION.json"):
  raw=(out/name).read_bytes();pieces=[raw[i:i+3072] for i in range(0,len(raw),3072)] or [b""]
  print(json.dumps({"record":"ROOT197_HEAD8_INPUT_BEGIN","name":name,"pin":pin(raw),"chunks":len(pieces)},sort_keys=True),flush=True)
  for i,part in enumerate(pieces):
   print(json.dumps({"record":"ROOT197_HEAD8_INPUT_CHUNK","name":name,"index":i,"chunks":len(pieces),"data":base64.b64encode(part).decode()},sort_keys=True),flush=True)
  print(json.dumps({"record":"ROOT197_HEAD8_INPUT_END","name":name,"pin":pin(raw),"chunks":len(pieces)},sort_keys=True),flush=True)
 print(json.dumps({"record":"ROOT197_HEAD8_INPUT_COMPLETE","status":result["status"],"derivation_pin":dp,"cnf_pin":cnf_pin,"solver_calls":0}),flush=True)

if __name__=="__main__":main()
