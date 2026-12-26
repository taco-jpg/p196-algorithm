 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


function verifyOriginal205Recovery(input){
  const checks=[], evidence={};
  function check(name,condition,detail){if(!condition)throw Error(name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
  function fn(s,n){const match=new RegExp("^def "+n+"\\(","m").exec(s);if(!match)throw Error("Missing function "+n);const p=match.index;let q=s.indexOf("\ndef ",p+1);const end=s.indexOf("\nif __name__",p+1);if(q<0||(end>=0&&end<q))q=end;return s.slice(p,q<0?s.length:q);}
  function names(s){return [...s.matchAll(/^def ([^(]+)/gm)].map(m=>m[1]);}
  function positions(s,needle){const out=[];let p=-1;while((p=s.indexOf(needle,p+1))>=0)out.push(p);return out;}
  function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ak=Object.keys(a),bk=Object.keys(b);return ak.length===bk.length&&ak.every(k=>Object.prototype.hasOwnProperty.call(b,k)&&eq(a[k],b[k]));}
  const s=input.helper,w=input.workflow,m=JSON.parse(input.manifest),b=JSON.parse(input.original_manifest),r=input.recovery;
  for(const [key,field] of [["helper","original_helper"],["manifest","original_manifest"],["workflow","original_workflow"],["runner","runner"]])check("Pinned complete baseline "+key,git(input[field])===input.baseline_source_pins[key]);
  for(const key of ["helper","manifest","workflow"])check("Pinned selected complete "+key,git(input[key])===input.selected_source_pins[key]);
  let total=0;
  for(const file of input.inverse.files){
    let v=file.before;
    check(file.name+" baseline identity",git(v)===file.before_git_blob);
    for(const st of file.stages){
      if(git(v)!==st.before_git_blob||!eq(positions(v,st.old),st.positions)||st.count!==st.positions.length)throw Error("Forward stage "+st.label);
      v=v.split(st.old).join(st.new);
      if(git(v)!==st.after_git_blob)throw Error("Forward identity "+st.label);
      total++;
    }
    check(file.name+" complete forward",v===file.after&&git(v)===file.after_git_blob,{stages:file.stages.length});
    for(const st of [...file.stages].reverse()){
      for(const p of [...st.positions].reverse()){
        if(v.slice(p,p+st.new.length)!==st.new)throw Error("Inverse byte "+st.label);
        v=v.slice(0,p)+st.old+v.slice(p+st.new.length);
      }
      if(git(v)!==st.before_git_blob)throw Error("Inverse hash "+st.label);
    }
    check(file.name+" complete inverse",v===file.before);
  }
  check("All33 literal full-file stages",total===33);
  const oldNames=names(input.original_helper),newNames=names(s);
  const changed=oldNames.filter(n=>fn(input.original_helper,n)!==fn(s,n));
  const wanted=["validate_original202_content","expected_manifest","preflight","original_context","prepare","read_prepared","check_completion","collect_evidence"];
  check("Exact eight changed original functions",eq(changed,wanted),changed);
  check("Seventeen original functions exact",oldNames.length===25&&oldNames.length-changed.length===17);
  check("Three explicit new admission functions",eq(newNames.filter(n=>!oldNames.includes(n)),["validate_archived_protected_files","authenticate_recovery_carrier","recovery_carrier_context"])&&newNames.length===28);
  const specMatch=s.match(/SPEC = json\.loads\(r'''([\s\S]*?)'''\)/);
  check("Original202 authority literal unchanged",!!specMatch&&eq(JSON.parse(specMatch[1]),input.spec));
  const recoveryMatch=s.match(/RECOVERY205 = json\.loads\(r'''([\s\S]*?)'''\)/);
  check("Original205 authority literal complete",!!recoveryMatch&&eq(JSON.parse(recoveryMatch[1]),r));
  const historical=JSON.parse(input.historical205_manifest);
  check("Exact original205 historical source manifest",git(input.historical205_manifest)===r.manifest_git_blob&&historical.base_commit===r.base_commit);
  const projected=JSON.parse(input.manifest);delete projected.recovery_carrier205;delete projected.protected_instruction_omission;projected.continuation_source_git_blob=input.baseline_source_pins.helper;
  check("Manifest only helper pin and two additive fields",eq(projected,b)&&Object.keys(m).length===Object.keys(b).length+2);
  check("Candidate base remains NULL",m.base_commit===null);
  check("Original unchanged source/type/scope/resource contracts",eq(m.original,b.original)&&eq(m.scope,b.scope)&&eq(m.resource_limits,b.resource_limits)&&eq(m.imported_audit_inputs,b.imported_audit_inputs)&&eq(m.complete_public_types,b.complete_public_types));
  check("Corrected Audit2 only and complete20/188 interface",m.imported_audit_inputs.length===7&&m.imported_audit_inputs[2].git_blob==="06c14a43c24dc0eadcfb570f81f43b7620c46ad8"&&Object.keys(m.explicit_argument_counts).length===20&&Object.values(m.explicit_argument_counts).reduce((a,b)=>a+b,0)===188);
  const ar=m.imported_audit_inputs;
  check("Retain5/45 and execute15/143 only",ar.slice(0,2).reduce((a,x)=>a+x.endpoints.length,0)===5&&ar.slice(0,2).flatMap(x=>x.explicit_arguments).reduce((a,b)=>a+b,0)===45&&ar.slice(2).reduce((a,x)=>a+x.endpoints.length,0)===15&&ar.slice(2).flatMap(x=>x.explicit_arguments).reduce((a,b)=>a+b,0)===143);
  check("Unchanged imported runner remains exact",git(input.runner)==="0f22befed682b47c3c3d02d3bf097646db5ab331"&&input.runner.includes('directory = Path(prepared["original_directory"])'));
  const f=input.actual_failure_metadata;
  check("Actual205 provider values exact",r.source_commit===f.source_commit&&r.run_id===f.run_id&&r.job_id===f.job_id&&r.artifact.id===f.artifact.id&&r.artifact.bytes===f.artifact.size_in_bytes&&r.artifact.sha256===f.artifact.digest.slice(7));
  check("Actual raw205 binding and failure pins exact",eq(r.raw_receipt_pins,f.collector.pins));
  check("Actual pre-restoration failure retained",f.source_compilations===0&&f.kernel_replay_invocations===0&&f.new_imported_examples===0&&r.failure.message==="Missing regular file: AGENTS.md");
  const productNames=[];
  for(const mod of input.accepted_module_order){const path=mod.replace(/\./g,"/"),stem="lean/.lake/build/lib/lean/"+path,ir="lean/.lake/build/ir/"+path;productNames.push(stem+".olean",stem+".olean.hash",stem+".ilean",stem+".ilean.hash",stem+".trace",ir+".c",ir+".c.hash");}
  check("All315 original product names from45 modules",input.accepted_module_order.length===45&&new Set(productNames).size===315);
  check("Exact original205319 missing entries",eq([...productNames,...r.expected_missing_nonproducts].sort(),f.collector.missing)&&f.collector.missing.length===319);
  check("Actual18439 copied/no custody errors",f.collector.copied_files===18439&&eq(f.collector.custody_errors,[])&&r.expected_bound_payloads===18439);
  const ag=input.historical_agents_source;
  check("Actual original202 Git AGENTS identity",ag.sha==="08af4a0f492127612e865341a43a1f9a8dc9037f"&&git(ag.content)===ag.sha&&bytes(ag.content).length===4678&&r.historical_instruction.source_commit===input.spec.source_commit);
  const instr=fn(s,"validate_archived_protected_files"),carrier=fn(s,"authenticate_recovery_carrier");
  check("Instruction omission exact singleton",instr.includes('omitted == set(historical["required_omitted_protected_paths"]) == {"AGENTS.md"}'));
  check("Instruction current/source and authenticated intake all bound",instr.includes('git_blob(raw) == historical["computed_git_blob"]')&&instr.includes('len(raw) == historical["bytes"]')&&instr.includes('t.check_record(raw, pin, "Original202 authenticated instruction identity")'));
  check("Archive omission cannot be filled",instr.includes('name not in binding["files"]')&&instr.includes('not t.safe_path(directory, name).exists()')&&instr.includes('not t.safe_path(directory, name).is_symlink()'));
  check("All other protected files remain archive-only",instr.includes('if name == "AGENTS.md":')&&instr.includes('else:\n            t.check_record(t.regular_bytes(directory, name), pin,'));
  check("Exact omission evidence returned and retained",s.includes('"instruction_omissions": instruction_omissions')&&s.includes('"original_protected_instruction_omissions": copy.deepcopy(validated["instruction_omissions"])')&&s.includes('"original_instruction_omissions": copy.deepcopy(validated["instruction_omissions"])'));
  check("Complete carrier membership/hash/no extras checks",carrier.includes('disk == set(files) | {"artifact-bindings.json"}')&&carrier.includes('stream_record(t.safe_path(directory, name)) == pin')&&carrier.includes('not path.is_symlink()'));
  check("Carrier exact historical failure object",carrier.includes('failure == {')&&carrier.includes('"failed_at": "VALIDATING_ORIGINAL202"')&&carrier.includes('"error": copy.deepcopy(RECOVERY205["failure"])'));
  check("Nested202 complete inventory kept once",carrier.includes('expected_names = set(nested_binding["files"]) | {"artifact-bindings.json"}')&&carrier.includes('files[prefix + name] == pin'));
  check("No synthetic archive instruction insertion",!instr.includes("write_")&&!instr.includes("copyfile")&&!instr.includes("os.link")&&!instr.includes("install_exact"));
  const prep=fn(s,"prepare"),reader=fn(s,"read_prepared"),final=fn(s,"check_completion"),collect=fn(s,"collect_evidence");
  check("Preparation chooses exact205 and nested202",prep.includes('expected_carrier = tmp / (RUNTIME + "-original205-donor")')&&prep.includes('expected_directory = expected_carrier / "original" / "original202"')&&prep.indexOf("authenticate_recovery_carrier")<prep.indexOf("authenticate_archive")&&prep.indexOf("validate_original202_content")<prep.indexOf("t.install_exact"));
  check("Readback binds both directories",reader.includes('receipt["carrier_directory"]')&&reader.includes('"-original205-donor") / "original" / "original202"'));
  check("Final repeats complete205 and original202 authentication",final.includes('authenticate_recovery_carrier(Path(prepared["carrier_directory"]), root, t)')&&final.includes('authenticate_archive(Path(prepared["original_directory"]), root, t)')&&final.includes('prepared["recovery_carrier"] == recovery_carrier_context'));
  check("Final original intake authority resolves to actual collected nested202",final.includes('"original_intake_authority_path": "original/original205/original/original202/" + SPEC["original_intake"]')&&!final.includes('"original_intake_authority_path": "original/original202/"'));
  check("Original315 byte/stat epoch remains enforced",final.includes('after == prepared["installed315_fingerprints"]')&&final.includes('current["all315_product_fingerprints_before"]')&&final.includes('current["all315_product_fingerprints_after"]'));
  check("Genuine7514 ledger equality remains exact",final.includes('SPEC["raw_receipt_pins"][t.LEDGER]')&&final.includes('ledger_raw == t.regular_bytes(directory, t.LEDGER)')&&m.original.original_ledger_bytes===7514);
  check("Collector complete205 hardlinks only original payload",collect.includes('copy_file(path, "original/original205/" + name, original=True)')&&collect.includes('actual_original = {name[len("original/original205/"):]')&&collect.includes('original=False')&&collect.includes('shutil.copyfile(source, destination)'));
  check("Current AGENTS evidence remains separate top-level",collect.includes('{t.LEDGER, "AGENTS.md"}')&&collect.includes('"original_view_prefix": "original/original205/original/original202/"')&&collect.includes('"historical_instruction_archive_omissions": ["AGENTS.md"]'));
  check("Only one physical download and exact205 run",positions(w,"uses: actions/download-artifact@v4").length===1&&w.includes("artifact-ids: 17891790786")&&w.includes("run-id: 51895353563")&&!w.includes("artifact-ids: 17889833128")&&!w.includes("run-id: 51890937196"));
  check("Workflow helper/runner pins exact",w.includes(input.selected_source_pins.helper)&&w.includes(input.baseline_source_pins.runner));
  check("No canonical verifier/source replay command",!w.includes("tools/verify.py")&&!w.includes("lake build")&&!w.includes("kernel_replay.py")&&!fn(s,"authenticate_recovery_carrier").includes("subprocess"));
  check("Existing300/900/60 and8GiB serial limits unchanged",w.includes("timeout-minutes: 60")&&positions(w,"timeout 300").length===2&&positions(w,"timeout 900").length===1&&positions(w,"ulimit -v 8388608").length===3&&w.includes('LEAN_NUM_THREADS: "1"')&&eq(m.resource_limits,b.resource_limits));
  check("Six-path preflight guard not broadened",fn(s,"preflight").includes('set(changed) <= allowed')&&fn(s,"preflight").includes('(HELPER_NAME, RUNNER_NAME, MANIFEST_NAME, WORKFLOW_NAME)')&&fn(s,"preflight").includes('{SPEC["corrected_audit"]["new_path"], SPEC["workflow"]}'));
  const synthBase={omitted:["AGENTS.md"],archiveNames:["source.lean"],diskNames:["source.lean"],symlinks:[],git:ag.sha,byteCount:4678,pin:{bytes:4678,sha256:"synthetic-identical"},actual:{bytes:4678,sha256:"synthetic-identical"}};
  function instructionModel(x){return eq([...x.omitted].sort(),["AGENTS.md"])&&!x.archiveNames.includes("AGENTS.md")&&!x.diskNames.includes("AGENTS.md")&&!x.symlinks.includes("AGENTS.md")&&x.git===ag.sha&&x.byteCount===4678&&eq(x.pin,x.actual);}
  check("Synthetic sole omission accepted",instructionModel(synthBase));
  for(const [label,patch] of [
    ["extra omitted file",{omitted:["AGENTS.md","source.lean"]}],["no recorded omission",{omitted:[]}],
    ["bound archive instruction",{archiveNames:["AGENTS.md"]}],["unbound archive instruction",{diskNames:["AGENTS.md"]}],
    ["instruction symlink",{symlinks:["AGENTS.md"]}],["wrong Git source",{git:"0".repeat(40)}],
    ["wrong bytes",{byteCount:4679}],["wrong authenticated intake",{actual:{bytes:4678,sha256:"synthetic-different"}}]
  ])check("Synthetic rejects "+label,!instructionModel({...synthBase,...patch}));
  evidence.changed_functions=changed;evidence.source_stages=18;evidence.workflow_stages=11;evidence.manifest_stages=4;evidence.original_data_records_acquired=0;evidence.python_or_native_executions=0;
  return {schema:"p196-original205-recovery-author-mechanical-v1",status:"PASS",checks,check_count:checks.length,evidence,scope:"Source/inverse/interface checks and explicit synthetic predicate tests only; no original archive/provider acquisition or controller/native execution."};
}
return verifyOriginal205Recovery(input);
