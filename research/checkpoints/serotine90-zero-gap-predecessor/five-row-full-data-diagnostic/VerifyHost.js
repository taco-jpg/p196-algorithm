function verifyFullDataDiagnosticHost(I) {
  const U=Function(I.byte_utility+";return P196RawDataBytes;")();
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[];
  function check(name,value){if(!value)throw Error("FAIL: "+name);checks.push({name,status:"PASS"});}
  const files=Object.fromEntries(I.inverse.files.map(f=>[f.path,f]));
  for(const f of I.inverse.files){
    if(f.before_identity)check(f.path+" whole old identity",eq(id(f.before),f.before_identity));
    if(f.after_identity)check(f.path+" whole selected identity",eq(id(f.after),f.after_identity));
    if(f.stages){
      let forward=f.before;
      for(const s of f.stages){
        const positions=s.positions||[s.position];
        for(let i=positions.length-1;i>=0;i--){
          const p=positions[i];
          check(f.path+" "+s.label+" original position "+i,forward.slice(p,p+s.before.length)===s.before);
          forward=forward.slice(0,p)+s.after+forward.slice(p+s.before.length);
        }
      }
      check(f.path+" complete forward reconstruction",forward===f.after);
      let back=f.after;
      for(const s of [...f.stages].reverse()){
        const positions=s.positions||[s.position];
        for(let i=positions.length-1;i>=0;i--){
          const p=positions[i]+i*(s.after.length-s.before.length);
          check(f.path+" "+s.label+" inverse position "+i,back.slice(p,p+s.after.length)===s.after);
          back=back.slice(0,p)+s.before+back.slice(p+s.after.length);
        }
      }
      check(f.path+" complete inverse reconstruction",back===f.before);
    }
  }
  const c=files["diagnose.py"].after,w=files["workflow.yml"].after;
  const m=JSON.parse(files["manifest.json"].after),a=JSON.parse(files["activation.json"].after);
  const start=c.indexOf("EXPECTED = ")+11,end=c.indexOf("\nPACKET = ",start);
  const expected=JSON.parse(c.slice(start,end).replace(/\bFalse\b/g,"false").replace(/\bTrue\b/g,"true"));
  const withoutPin={...m};delete withoutPin.controller_source_git_blob;
  check("controller complete expected manifest equality",eq(expected,withoutPin));
  check("manifest authenticates exact controller",m.controller_source_git_blob===id(c).computed_git_blob);
  check("one exact full-data source",m.sources.length===1&&m.sources[0].name==="baseline"&&m.sources[0].path==="Baseline.lean.txt"&&
    m.sources[0].computed_git_blob==="830e546be17afc4e0dc810fffdbba554b4f5e333"&&
    eq(id(I.source),Object.fromEntries(["bytes","computed_git_blob","sha256"].map(k=>[k,m.sources[0][k]]))));
  check("source imports only Std",eq([...I.source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),["Std"]));
  check("resource limits literal",eq(m.limits,JSON.parse(files["manifest.json"].before).limits));
  check("canonical main-module path unchanged",m.module_relative_path==="P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.lean");
  check("no original inputs or accepted replays",eq(m.parent_artifacts,[])&&m.accepted_proof_replays===0&&m.project_acceptance===false&&m.output_objects_requested===false);
  check("exact four raw outputs",eq(m.raw_export.files,["report.json","version.log","baseline.log","toolchain-install.log"]));
  check("single case reporting",c.includes('assert len(report["cases"]) == 1')&&!c.includes('assert len(report["cases"]) == 2'));
  const helperNames=["record_bytes","file_record","save_report","group_exists","interrupt","observe","export_raw_files"];
  function fn(raw,name){const p=raw.indexOf("\ndef "+name+"("),q=raw.indexOf("\ndef ",p+1);return raw.slice(p,q<0?raw.indexOf('\nif __name__',p):q);}
  for(const n of helperNames)check("literal prior reviewed helper "+n,fn(c,n)===fn(files["diagnose.py"].before,n));
  check("inactive activation exact fields",eq(Object.keys(a),["schema","enabled","manifest_git_blob","base_commit","request_id"])&&a.enabled===false&&a.base_commit===null&&a.request_id===null);
  check("activation manifest hash",a.manifest_git_blob===id(files["manifest.json"].after).computed_git_blob);
  const pins={};for(const match of w.matchAll(/"(diagnose\.py|manifest\.json|Baseline\.lean\.txt)": "([0-9a-f]{40})"/g))pins[match[1]]=match[2];
  check("workflow exact three body pins",eq(pins,{"diagnose.py":id(c).computed_git_blob,"manifest.json":id(files["manifest.json"].after).computed_git_blob,"Baseline.lean.txt":id(I.source).computed_git_blob}));
  check("workflow excludes eager input",!w.includes("EagerKey")&&!w.includes("eager.log"));
  check("workflow activation-only path and pinned branch",w.includes("paths:\n      - "+m.packet+"/activation.json")&&w.includes("branches: ["+m.branch+"]"));
  check("workflow exact resources and no retry attempt",w.includes("if: github.run_attempt == 1")&&w.includes("ulimit -v 8388608")&&w.includes("timeout --kill-after=10s 240 python3 -B")&&w.includes("contents: read"));
  check("workflow exact two-path boundary",w.includes("assert activation_path in changed and changed <= {activation_path, workflow_path}"));
  check("native invocation and group cleanup unchanged",fn(c,"observe")===fn(files["diagnose.py"].before,"observe")&&c.includes('"lean", "-j1", "--root=" + str(case_dir), str(local)'));
  check("prior inactive activation preserved exactly",id(files["activation.json"].before).computed_git_blob==="d828354404089bb3982a949bbc26974bc1a6cc54");
  return {schema:"p196-full-data-diagnostic-host-checks-v1",status:"SOURCE_ONLY_PASS_NOT_EXECUTED",passed:checks.length,checks,
    cases:1,raw_files:4,unchanged_helpers:7,resource_limits:m.limits,source:id(I.source),
    native_invocations:0,original_provider_acquisitions:0,accepted_proof_replays:0,ref_mutations:0};
}
