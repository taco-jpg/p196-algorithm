
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function stableJSON(v) {
  if(Array.isArray(v)) return "["+v.map(stableJSON).join(",")+"]";
  if(v&&typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stableJSON(v[k])).join(",")+"}";
  return JSON.stringify(v);
}
function identical(a,b){return stableJSON(a)===stableJSON(b);}
function pyJSONGlobals(source){
  const matches=[...source.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)], out={};
  for(let i=0;i<matches.length;i++){
    const m=matches[i],end=i+1<matches.length?matches[i+1].index:source.length;
    try{out[m[1]]=JSON.parse(source.slice(m.index+m[0].length,end).trim());}catch(_){}
  }
  return out;
}
function topDef(source,name){
  const start=source.indexOf("def "+name+"(");
  if(start<0)throw Error("Missing function "+name);
  const ends=[source.indexOf("\ndef ",start+1),source.indexOf('\nif __name__ == "__main__":',start+1)].filter(x=>x>=0);
  return source.slice(start,ends.length?Math.min(...ends):source.length).trimEnd();
}
function pythonDelimiterSanity(source){
  const stack=[];let i=0,strings=0;
  while(i<source.length){
    const ch=source[i];
    if(ch==="#"){const n=source.indexOf("\n",i);i=n<0?source.length:n+1;continue;}
    if(ch==='"'||ch==="'"){
      const triple=source.slice(i,i+3)===ch.repeat(3),quote=ch.repeat(triple?3:1);
      i+=quote.length;let closed=false;
      while(i<source.length){
        if(source[i]==="\\"){i+=2;continue;}
        if(source.slice(i,i+quote.length)===quote){i+=quote.length;closed=true;strings++;break;}
        i++;
      }
      if(!closed)throw Error("Unclosed Python string");
      continue;
    }
    if("([{".includes(ch))stack.push(ch);
    else if(")]}".includes(ch)){
      const expected={")":"(","]":"[","}":"{"}[ch];
      if(stack.pop()!==expected)throw Error("Mismatched Python delimiter at "+i);
    }
    i++;
  }
  if(stack.length)throw Error("Unclosed Python delimiter");
  if(/^\t/m.test(source))throw Error("Tab indentation");
  return {strings,balanced_delimiters:true,python_ast_executed:false};
}
function verifyJournal(j){
 const records=[];
 for(const f of j.files){
  if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("Journal endpoints "+f.filename);
  let s=f.before;
  for(const stage of f.stages){
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Forward initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("Forward position "+stage.name);
    s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);
   }
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Forward terminal "+stage.name);
  }
  if(s!==f.after)throw Error("Whole forward "+f.filename);
  for(const stage of [...f.stages].reverse()){
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Inverse initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    const at=p.offset+stage.spans.filter(q=>q.offset<p.offset).reduce((n,q)=>n+q.after.length-q.before.length,0);
    if(s.slice(at,at+p.after.length)!==p.after)throw Error("Inverse position "+stage.name);
    s=s.slice(0,at)+p.before+s.slice(at+p.after.length);
   }
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Inverse terminal "+stage.name);
  }
  if(s!==f.before)throw Error("Whole inverse "+f.filename);
  records.push({file:f.filename,stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.spans.length,0),forward_exact:true,inverse_exact:true});
 }
 return records;
}
function pyExports(wrapper,targets){
 const out=new Set(["__file__","__name__",...[...wrapper.matchAll(/^(?:def )?([A-Za-z_]\w*)\s*(?:=|\()/gm)].map(m=>m[1])]);
 for(const match of wrapper.matchAll(/for _name in \(([\s\S]*?)\):/g)){
  for(const m of match[1].matchAll(/"([A-Za-z_]\w*)"/g))out.add(m[1]);
 }
 for(const name of Object.keys(targets))out.add(name);
 return out;
}
function refs(source,prefix){return [...new Set([...source.matchAll(new RegExp("\\b"+prefix+"\\.([A-Za-z_]\\w*)","g"))].map(m=>m[1]))].sort();}


function verifySixFront(input) {
 const checks=[];
 const check=(name,condition,details)=>{if(!condition)throw Error(name);checks.push({name,pass:true,...(details===undefined?{}:{details})});};
 for(const name of ["contract","core","constants","manifest","registry","baseline_manifest"])
  check("Immutable "+name,gitBlob(input[name])===input[name+"_git_blob"]);
 const c=JSON.parse(input.contract),g=pyJSONGlobals(input.constants),m=JSON.parse(input.manifest),b=JSON.parse(input.baseline_manifest),r=JSON.parse(input.registry);
 const p=input.journal.files[0].after,a=input.journal.files[1].after;
 const inverse=verifyJournal(input.journal);
 check("Two complete forwards and inverses",inverse.length===2&&inverse.every(x=>x.forward_exact&&x.inverse_exact),inverse);
 check("24 stages25 positions",inverse.reduce((n,x)=>n+x.stages,0)===24&&inverse.reduce((n,x)=>n+x.positions,0)===25);
 check("Lexical Python delimiter checks only",[p,a].every(s=>pythonDelimiterSanity(s).balanced_delimiters));
 check("Packet paths",p.includes('packet = root / "'+c.packet+'"')&&a.includes('packet = root / "'+c.packet+'"')&&g.APPLICATION_PACKET===c.packet);
 check("Six ordered roots",identical(g.APPLICATION_MODULES,c.closure.fresh)&&g.APPLICATION_MODULES.length===6&&new Set(g.APPLICATION_MODULES).size===6);
 check("Selected preventive ba788",g.APPLICATION_BLOBS[g.APPLICATION_MODULES[0]]==="ba788edc1f94f8abe57de6ec3d8a7662e0111fbb");
 const arities=[13,10,10,12,9,9,23,10,10];
 check("Six fresh six FIRST nine endpoints106 args",m.expected_fresh_modules===6&&m.expected_fresh_replays===6&&m.expected_audited_endpoints===9&&identical(Object.values(g.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),arities)&&arities.reduce((x,y)=>x+y,0)===106);
 check("Three imported accepted modules",identical(g.APPLICATION_IMPORTED_MODULES,c.closure.actual_old_imports)&&g.APPLICATION_IMPORTED_MODULES.length===3&&m.expected_imported_project_modules===3);
 check("45 originals315products316files24owners",m.expected_restored_project_modules===45&&m.expected_original_product_count===315&&m.expected_installed_file_count===316&&Object.keys(m.ownership_file_blobs).length===24&&Object.keys(m.accepted_dependencies).length===45);
 const oldFields=["accepted_dependencies","dependency_donors","acceptance_authorities","ownership_files","ownership_file_blobs","ownership_file_donors","donors","live_ledger_donor","known_absent_accepted_ledger_keys","additional_ledger_membership","resource_limits"];
 check("Eleven historical manifest fields unchanged",oldFields.every(k=>identical(m[k],b[k])),oldFields);
 check("39 fields and NULL-base",Object.keys(m).length===39&&m.base_commit===null&&m.restorer_source_git_blob===input.core_git_blob&&p.includes("assert len(manifest) == 39"));
 check("Exact manifest guard in both files",p.includes('assert manifest == t.expected_manifest(manifest["restorer_source_git_blob"], base)')&&a.includes('assert manifest == t.expected_manifest(t.git_blob(t.regular_bytes(packet, "restore_inputs.py")), manifest["base_commit"])'));
 check("Separate concrete carrier guard",p.includes("t.require_carrier211_pins()")&&p.includes('assert manifest["acquisition_carrier"] == t.carrier_metadata()')&&identical(m.acquisition_carrier,c.acquisition_carrier));
 check("Old logical208 differs from physical failed211",m.live_ledger_donor==="continuation202"&&m.donors.length===1&&m.donors[0].run_id===51898600920&&m.acquisition_carrier.run_id===51901881711&&m.acquisition_carrier.native_outcomes_required===false);
 check("Target guard invokes carrier",topDef(input.core,"require_application_target_pins").includes("require_carrier211_pins()"));
 check("Four exact peer records",identical(m.source_peer_indexes,c.source_peer_indexes)&&m.source_peer_indexes.length===4&&p.includes('assert manifest["source_peer_indexes"] == [*t.SOURCE_PEER_INDEXES, t.PREVENTIVE_SOURCE_PEER]'));
 check("Twelve helper pins",Object.keys(m.authority_helper_blobs).length===12&&identical(m.authority_helper_blobs,c.companion_interface.helper_paths)&&p.includes('assert len(t.APPLICATION_AUTHORITY_HELPERS) == 12'));
 check("Ledger absence and membership guards",p.includes('assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS')&&p.includes('assert manifest["additional_ledger_membership"] == "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION"'));
 check("Clean-base absent/add-only six roots and registry",p.includes('assert active == expected, sorted(active)')&&p.includes('["git", "cat-file", "-e", base + ":" + name]')&&p.includes('git("diff", "--name-status", base, "HEAD", "--", name).split("\\t", 1)[0] == "A"'));
 check("Canonical protected controls",p.includes('subprocess.run(["git", "diff", "--exit-code", base, "HEAD", "--", *protected], check=True)')&&p.includes('"tools/verify.py", "tools/lean_source.py"')&&p.includes('"AGENTS.md"'));
 check("Exact checkpoint/source/print coupling",p.includes('assert source == (root / target["source_checkpoint_path"]).read_bytes()')&&p.includes("t.require_application_audit_contract(manifest, module, source)")&&p.includes("== t.APPLICATION_SOURCE_AUDITS[module]"));
 const literals=[];
 for(const module of g.APPLICATION_MODULES){
  const s=input.literals.find(x=>x.kind==="source"&&x.module===module),u=input.literals.find(x=>x.kind==="audit"&&x.module===module),rec=g.APPLICATION_IMPORTED_AUDIT_INPUTS.find(x=>x.module===module);
  if(!s||!u||gitBlob(s.content)!==g.APPLICATION_BLOBS[module]||gitBlob(u.content)!==rec.git_blob)throw Error("Source/audit pin "+module);
  const imports=[...s.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
  if(!identical(imports,g.APPLICATION_IMPORTS[module]))throw Error("Imports "+module);
  const prints=[...s.content.matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1].startsWith(module+".")?x[1]:module+"."+x[1]);
  if(!identical(prints,g.APPLICATION_SOURCE_AUDITS[module]))throw Error("Prints "+module);
  if([...u.content.matchAll(/^example\b/gm)].length!==rec.endpoints.length)throw Error("Example count "+module);
  for(const e of rec.endpoints){
   const head=g.APPLICATION_PUBLIC_TYPES[e],ex=head.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
   if(!head||s.content.split(head+" := by").length-1!==1||u.content.split(ex+" := by").length-1!==1)throw Error("Full delimiter "+e);
   let depth=0,start=0,count=0;for(let i=0;i<head.length;i++){
    if(head[i]==="("){if(!depth)start=i+1;depth++;}
    if(head[i]===")"){depth--;if(!depth){const x=head.slice(start,i),at=x.indexOf(":");if(at>=0)count+=x.slice(0,at).trim().split(/\s+/).filter(Boolean).length;}}
   }
   if(count!==g.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e])throw Error("Arity "+e);
   literals.push({endpoint:e,explicit_arguments:count,source_git_blob:s.sha,audit_git_blob:u.sha,complete_source_and_example_delimiters:true});
  }
 }
 check("Twelve bodies/nine full types106 derived arities",literals.length===9&&literals.reduce((n,x)=>n+x.explicit_arguments,0)===106,literals);
 check("Both exact declaration delimiters retained",p.includes('text.count(header + " := by") == 1')&&a.includes('source.count(header + " := by") == 1'));
 check("Registry complete root and endpoint order",identical(Object.keys(r),[g.APPLICATION_PROJECT])&&identical(r[g.APPLICATION_PROJECT].roots,g.APPLICATION_MODULES)&&identical(r[g.APPLICATION_PROJECT].modules,g.APPLICATION_MODULES)&&identical(r[g.APPLICATION_PROJECT].endpoints,g.APPLICATION_AUDITS));
 check("Six audit inputs and arity list",identical(m.imported_audit_inputs,g.APPLICATION_IMPORTED_AUDIT_INPUTS)&&a.includes('len(inputs) == 6')&&a.includes('[13,10,10,12,9,9,23,10,10]')&&a.includes('sum(n for row in inputs for n in row["explicit_arguments"]) == 106'));
 check("357 complete product before/after epoch",45*7+6*7===357&&a.includes('len(before) == 357')&&a.includes('for module in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES for name in t.build_paths(module)')&&a.includes('assert after == before'));
 check("Receipt schema/status/357 fields",a.includes(c.companion_interface.imported_schema)&&a.includes(c.companion_interface.imported_status)&&a.includes(c.companion_interface.imported_before_field)&&a.includes(c.companion_interface.imported_after_field));
 check("Exact post-canonical ledger snapshot",a.includes('ledger_before = t.regular_bytes(root, t.LEDGER)')&&a.includes('assert t.regular_bytes(root,t.LEDGER) == ledger_before')&&a.includes('receipt["ledger_after"] = t.record(ledger_before)'));
 check("900 total60 per-file unchanged",a.includes('limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60')&&a.includes('timeout=min(limits["audit_file_wall_seconds"], remaining)')&&a.includes("time.monotonic() <= audit_deadline"));
 check("Exact lean input command/no objects",a.includes('command = ["lake", "env", "lean", str(local)]')&&!a.includes('"build"')&&!a.includes('"lean4checker"')&&!a.includes('"-o"')&&!a.includes('"-i"')&&!a.includes('"-c"'));
 check("Old compilations and replay invocations0",a.includes('"accepted_input_compilations":0, "kernel_replay_invocations":0'));
 check("Strict fresh workdir and exact file set",a.includes("assert not work.exists() and not work.is_symlink()")&&a.includes('assert {path.name for path in work.iterdir()} == expected_files')&&a.includes('assert all(path.is_file() and not path.is_symlink() for path in work.iterdir())'));
 check("Source/log raw identities in each result",a.includes('"source":t.record(raw)')&&a.includes('"source_git_blob":row["git_blob"]')&&a.includes('"log":t.record(completed.stdout)')&&a.includes('receipt["results"].append(result)'));
 check("Failure receipt not erased",a.includes('except BaseException as error:')&&a.includes('receipt["status"]="FAILED_CLOSED"')&&a.includes('receipt["error"]={"type":type(error).__name__,"message":str(error)}'));
 check("No stale nine-source counters",![p,a].some(s=>/all378|ALL_THIRTEEN|== 182|== 378|actual-four-incoming-prefix-exclusions/.test(s)));
 const available=pyExports(input.core,g),used=refs(p+"\n"+a,"t"),missing=used.filter(x=>!available.has(x));
 check("All concrete t APIs resolved",missing.length===0,{count:used.length,names:used,missing});
 const resource=m.resource_limits;
 check("Host budgets1800/300/8GiB/serial1",resource.restore_wall_seconds===300&&resource.native_wall_seconds===1800&&resource.native_cpu_seconds===1800&&resource.virtual_memory_kib===8388608&&resource.lean_num_threads===1);
 const fields=[...new Set([...p.matchAll(/manifest\["([^"]+)"\]/g)].map(x=>x[1]))].sort();
 check("Every literal manifest field exists",fields.every(x=>Object.hasOwn(m,x)),fields);
 check("Source-only execution scope",Object.values(input.journal.execution).every(x=>x===false));
 return {schema:"p196-six-source-two-frontend-author-mechanical-v1",status:"PASS",checks_passed:checks.length,checks,inverse,literal_types:literals,api_names:used,manifest_fields:fields,scope:{fresh:6,replays:6,endpoints:9,explicit_arguments:106,imported_old:3,restored_old:45,old_products:315,installed_with_ledger:316,owners:24,final_products:357},execution:{pure_javascript:true,python_ast:false,python_controller:false,lean:false,provider:false,ref_changes:false}};
}
