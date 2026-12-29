import hashlib,json,pathlib,tempfile
P=pathlib.Path
def identity(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode("ascii")+b"\0"+b).hexdigest()}
def inspect(data):
 checks=[]
 def check(name,passed,detail=None):
  row={"name":name,"pass":bool(passed)}
  if detail is not None: row["detail"]=detail
  checks.append(row)
 old=data["old"]["body"];new=data["selected"]["body"];delta=json.loads(data["delta"]["body"])
 before=delta["replacement"]["old"];after=delta["replacement"]["new"]
 check("all_three_immutable_input_identities",all(all(identity(data[k]["body"].encode())[f]==data[k]["identity"][f] for f in ("bytes","sha256","git_blob")) for k in ("old","selected","delta")))
 check("delta_binds_both_exact_versions",delta["original"]["git_blob"]==data["old"]["identity"]["git_blob"] and delta["selected"]["git_blob"]==data["selected"]["identity"]["git_blob"])
 check("one_old_and_one_new_pin_definition",old.count(before)==1 and new.count(after)==1 and before.startswith("def pin(") and after.startswith("def pin("))
 check("exact_forward_entire_driver",old.replace(before,after,1)==new)
 check("exact_inverse_entire_driver",new.replace(after,before,1)==old)
 check("no_change_outside_pin",old.split(before)==new.split(after))
 check("stream_header_exact_git_blob_format",'hashlib.sha1(("blob "+str(size)+"\\0").encode())' in after)
 check("stream_one_mib_and_both_incremental_digests","block=stream.read(1048576)" in after and "count+=len(block);sha.update(block);git.update(block)" in after)
 check("count_matches_original_stat_size_before_return",'if count!=size: raise RuntimeError(' in after and after.index("if count!=size")<after.index("got="))
 check("all_three_original_identity_comparisons_retained",before[before.index(' for k in ("bytes"'):]==after[after.index(' for k in ("bytes"'):])
 gate_lines=lambda s:[l for l in s.splitlines() if 'run("compile"' in l or 'run("official-replay"' in l or 'run("imported-full-audit"' in l]
 check("all_three_native_commands_literal",gate_lines(old)==gate_lines(new) and len(gate_lines(new))==3,gate_lines(new))
 check("cpu_wall_memory_limits_literal",all(x in new for x in ['resource.RLIMIT_CPU,(180,180)','resource.RLIMIT_AS,(8589934592,8589934592)','p.wait(timeout=210)']) and old[old.index("def limits():"):]==new[new.index("def limits():"):])
 check("trust_one_strict_warnings_same_official_object",new.count('"--trust=1"')==2 and new.count('"-DwarningAsError=true"')==2 and 'run("official-replay",[str(checker),"--verbose",m["module"]])' in new)
 check("all_pre_post_and_provider_calls_literal",old[old.index("def write("):]==new[new.index("def write("):])
 ns={"P":P,"hashlib":hashlib};exec(after,ns)
 pin=ns["pin"]
 samples=[b"",b"abc",bytes(range(256)),("decimal reversal \u4e5d").encode(),b"x"*1048575,b"y"*1048576,b"z"*1048577]
 sample_rows=[]
 rejected=[]
 with tempfile.TemporaryDirectory(prefix="p196-streamed-pin-review-") as d:
  p=P(d)/"input.bin"
  for b in samples:
   p.write_bytes(b);want=identity(b);got=pin(p,want)
   sample_rows.append({"bytes":len(b),"pass":got==want})
  p.write_bytes(b"fixed bytes")
  exact=identity(b"fixed bytes")
  for key in ("bytes","sha256","git_blob"):
   wrong=dict(exact);wrong[key]=exact[key]+1 if key=="bytes" else "0"*len(exact[key])
   try: pin(p,wrong)
   except RuntimeError as e: rejected.append({"key":key,"pass":str(e).endswith(" "+key)})
   else: rejected.append({"key":key,"pass":False})
 check("seven_bounded_data_only_samples",all(x["pass"] for x in sample_rows),sample_rows)
 check("each_original_mismatch_key_rejected",all(x["pass"] for x in rejected),rejected)
 ref=data["runtime_reference"];actual=[]
 for label,path,want in [("lean",str(P(ref["lean_root"])/"bin/lean"),ref["runtime"]["lean"]),("checker",ref["checker"],ref["runtime"]["checker"]),("prior_unchanged_source",ref["source"]["path"],ref["source"]["identity"])]:
  got=pin(path,want);actual.append({"name":label,"path":path,"identity":got,"pass":all(got[k]==want[k] for k in ("bytes","sha256","git_blob"))})
 check("three_read_only_original_file_pins",all(x["pass"] for x in actual),actual)
 local=P("/workspace/scratch/0650993c5835/.root-epsilon-native/run_new_module_streaming_identity_v4.py")
 check("local_selected_driver_exact_git_body",local.read_bytes()==new.encode())
 return {"schema":"p196.independent.streaming-pin-first.v1","checks":checks,"passed":sum(x["pass"] for x in checks),"total":len(checks),"native_invocations":0,"checker_invocations":0,"provider_rebuilds":0,"provider_replays":0,"driver_invocations":0,"python_scope":"One data-only inspector; executes only the isolated pin function against bounded samples and existing files.","timing_cause_claim":None}
