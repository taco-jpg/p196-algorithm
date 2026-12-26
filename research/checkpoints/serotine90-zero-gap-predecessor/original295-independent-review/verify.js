
function u0Mask(s){
 let out="",depth=0,line=false,str=false,escape=false;
 for(let i=0;i<s.length;i++){
  const c=s[i],n=s[i+1];
  if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
  if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
  if(str){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')str=false;continue;}
  if(c==='"'){str=true;out+=c;}
  else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}
  else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}
  else out+=c;
 }
 if(depth||str)throw Error("Unclosed Lean comment/string");
 return out;
}
function u0Tokens(s){
 const c=u0Mask(s),r=/[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|:=|=>|<=|>=|[^\s]/gu;
 return [...c.matchAll(r)].map(m=>({v:m[0],a:m.index,b:m.index+m[0].length}));
}
function u0Norm(s){return u0Tokens(s).map(t=>t.v).join(" ");}
function u0Pairs(ts){
 const p=new Map(),st=[],open={"(":")","[":"]","{":"}","⟨":"⟩"},close=new Set(Object.values(open));
 for(let i=0;i<ts.length;i++){const x=ts[i].v;if(open[x])st.push(i);else if(close.has(x)){const k=st.pop();if(k===undefined||open[ts[k].v]!==x)throw Error("Mismatched delimiter");p.set(k,i);}}
 if(st.length)throw Error("Unclosed delimiter");return p;
}
function u0Expr(s){
 const ts=u0Tokens(s),pairs=u0Pairs(ts);
 function parse(a,b){
  while(a<b&&ts[a].v==="("&&pairs.get(a)===b-1){a++;b--;}
  const raw=a<b?s.slice(ts[a].a,ts[b-1].b):"";
  if(a>=b)return {kind:"empty",raw};
  if(ts[a].v==="∃"||ts[a].v==="∀"){
   let comma=-1;
   for(let i=a+1;i<b;i++){if(pairs.has(i)){i=pairs.get(i);continue;}if(ts[i].v===","){comma=i;break;}}
   if(comma<0)throw Error("Missing quantifier comma");
   return {kind:ts[a].v,raw,binder:s.slice(ts[a+1].a,ts[comma].a).trim(),body:parse(comma+1,b)};
  }
  const first={};
  for(let i=a;i<b;i++){if(pairs.has(i)){i=pairs.get(i);continue;}const v=ts[i].v;if(v==="∃"||v==="∀")break;if(["↔","→","∨","∧"].includes(v)&&first[v]===undefined)first[v]=i;}
  for(const v of ["↔","→","∨","∧"])if(first[v]!==undefined){const i=first[v];return {kind:v,raw,left:parse(a,i),right:parse(i+1,b)};}
  return {kind:"atom",raw};
 }
 return parse(0,ts.length);
}
function u0Shape(n){if(n.kind==="atom")return ["atom",u0Norm(n.raw)];if(n.kind==="empty")return ["empty"];if(["∃","∀"].includes(n.kind))return [n.kind,u0Norm(n.binder),u0Shape(n.body)];return [n.kind,u0Shape(n.left),u0Shape(n.right)];}
function u0Eq(a,b){return JSON.stringify(u0Shape(u0Expr(a)))===JSON.stringify(u0Shape(u0Expr(b)));}
function u0Flat(n,k="∧"){return n.kind===k?[n.left,...u0Flat(n.right,k)]:[n];}
function u0Decls(s){
 const clean=u0Mask(s),re=/^(?:(private)\s+)?(theorem|lemma|def|example)(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?/gm,ms=[...clean.matchAll(re)].filter(m=>m[2]==="example"||m[3]);
 return ms.map((m,j)=>{
  const begin=m.index,kind=m[2],name=kind==="example"?"example"+j:m[3];
  let end=ms[j+1]?.index??s.length;
  for(const q of [/^#print\b/gm,/^end(?:\s|$)/gm]){q.lastIndex=begin;const z=q.exec(clean);if(z&&z.index<end)end=z.index;}
  const segment=s.slice(begin,end).trimEnd(),ts=u0Tokens(segment),pairs=u0Pairs(ts);
  let colon=-1,assign=-1;
  for(let i=0;i<ts.length;i++){if(pairs.has(i)){i=pairs.get(i);continue;}if(ts[i].v===":"&&colon<0)colon=i;if(ts[i].v===":="){assign=i;break;}}
  if(colon<0||assign<0)throw Error("Missing declaration boundaries "+name);
  const prefix=segment.slice(0,ts[colon].a).trimEnd(),header=segment.slice(0,ts[assign].a).trimEnd(),result=segment.slice(ts[colon].b,ts[assign].a).trim();
  const args=[];
  for(let i=0;i<colon;i++){
   if(!["(","{"].includes(ts[i].v))continue;
   const end=pairs.get(i);if(end===undefined)throw Error("Binder unmatched");
   let c=-1;for(let k=i+1;k<end;k++){if(pairs.has(k)){k=pairs.get(k);continue;}if(ts[k].v===":"){c=k;break;}}
   if(c<0)throw Error("Binder type missing "+name);
   const names=ts.slice(i+1,c).map(t=>t.v),type=segment.slice(ts[c].b,ts[end].a).trim();
   for(const name of names)args.push({name,type});
   i=end;
  }
  return {name,kind,private:!!m[1],line:s.slice(0,begin).split("\n").length,body:segment,header,prefix,result,args,proof:segment.slice(ts[assign].a)};
 });
}
function u0Rename(s,m){return u0Tokens(s).map(t=>Object.prototype.hasOwnProperty.call(m,t.v)?m[t.v]:t.v).join(" ");}


function verifyOriginal295Independent(I){
 const E=JSON.parse(I.root_input_text),U=Function(E.byte_utility+";return P196RawDataBytes;")();
 const rows=[],ck=(g,n,p)=>rows.push({group:g,name:n,pass:!!p});
 const eq=(g,n,a,b)=>ck(g,n,U.equalLosslessValues(a,b));
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),parse=s=>U.parseLosslessJSON(s).value,sort=x=>[...x].sort();
 const source="1f6499c8a51ac0b19f843897c4ef9e30724e27e6",base="8c3bdd72ef22870a3a1add6f2ed9f12616b02243",version="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)";
 const R=parse(E.canonical_raw),A=parse(E.acceptance_raw),F=parse(E.imported_raw),N=parse(E.intake_raw),M=parse(E.manifest_raw),run=parse(E.run_raw),jobs=parse(E.jobs_raw),provider=parse(E.provider_raw);
 const texts={root_input:I.root_input_text,root_verifier:I.root_verifier_text,root_checks:I.root_checks_text,root_admission:I.root_admission_text,transport:I.original_job_transport_text,extraction:I.extraction_manifest_text,parser:I.extraction_parser_text,canonical_verifier_source:I.canonical_verifier_source,core_source:I.current_core_source,canonical:E.canonical_raw,acceptance:E.acceptance_raw,imported:E.imported_raw,intake:E.intake_raw,manifest:E.manifest_raw,run:E.run_raw,jobs:E.jobs_raw,provider:E.provider_raw,canonical_stdout:E.canonical_log};
 for(const [role,text]of Object.entries(texts)){const p=I.recorded_inputs[role];eq("raw_identity",role+" full identity",id(text),{bytes:p.bytes,computed_git_blob:p.git_blob,sha256:p.sha256});}
 const transport=JSON.parse(I.original_job_transport_text),log=transport.structuredContent.content,logId=I.recorded_inputs.log;
 eq("raw_identity","whole original log identity",id(log),{bytes:logId.bytes,computed_git_blob:logId.git_blob,sha256:logId.sha256});
 const X=Function("return ("+I.extraction_parser_text+")")()(log,E.byte_utility),ex=JSON.parse(I.extraction_manifest_text);
 eq("transport","four roles",sort(Object.keys(X.files)),sort(["canonical_report","full_acceptance","full_imported_audits","current_intake"]));
 eq("transport","43 chunks / four files / raw1993505",[X.chunk_count,X.raw_files,X.total_raw_bytes],[43,4,1993505]);
 eq("transport","original BOM positions",X.transport_bom_lines,[1,546]);
 eq("transport","no unavailable or malformed records",[X.visibility,X.malformed_json_lines],[[],[]]);
 eq("transport","whole extraction manifest",X.manifest,ex.manifest);
 const ls=log.split("\n");
 for(const [role,key]of Object.entries({canonical_report:"canonical_raw",full_acceptance:"acceptance_raw",full_imported_audits:"imported_raw",current_intake:"intake_raw"})){
  const f=X.files[role];eq("transport",role+" complete raw",f.text,E[key]);eq("transport",role+" complete identity",f.identity,id(E[key]));
  let pos=0;for(let j=0;j<f.parts.length;j++){
   const p=f.parts[j],s=ls[p.log_line-1].replace(/\r$/,"").replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z\s+/,""),q=JSON.parse(s),raw=U.decodeCanonicalBase64(q.data);
   eq("transport",role+" chunk"+j+" position",[p.index,p.offset],[j,pos]);
   eq("transport",role+" chunk"+j+" raw identity",U.rawIdentity(raw),p.raw);
   eq("transport",role+" chunk"+j+" transport identity",id(q.data),p.transport);
   ck("transport",role+" chunk"+j+" bounded",raw.length>0&&raw.length<=49152&&(j===f.parts.length-1||raw.length===49152));pos+=raw.length;
  }eq("transport",role+" whole offset",pos,f.identity.bytes);
 }
 eq("lossless","unsafe integers retained",[X.files.full_acceptance.lossless_statistics.tagged_numbers,X.files.current_intake.lossless_statistics.tagged_numbers,X.files.full_imported_audits.lossless_statistics.tagged_numbers],[644,519,1297]);
 const [l0,l1]=ex.canonical_log_extraction.lines;
 const stdout=ls.slice(l0-1,l1).map(s=>s.replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z /,"")).join("\n")+"\n";
 eq("transport","exact canonical stdout projection",stdout,E.canonical_log);
 eq("transport","canonical stdout full identity",id(stdout),ex.canonical_log_extraction.identity);
 eq("terminal","exact successful run",[run.id,run.run_attempt,run.head_sha,run.status,run.conclusion],[52011149153,1,source,"completed","success"]);
 eq("terminal","one job",jobs.total_count,1);const job=jobs.jobs[0];
 eq("terminal","exact successful job",[job.id,job.run_id,job.run_attempt,job.head_sha,job.status,job.conclusion],[160813593027,52011149153,1,source,"completed","success"]);
 for(let n=1;n<=13;n++){const s=job.steps.find(x=>x.number===n);ck("terminal","successful stage"+n,s&&s.status==="completed"&&s.conclusion==="success");}
 for(const [a,b]of [[3,7],[4,7],[6,7],[7,8],[8,9],[9,10],[10,11],[11,12],[12,13]]){const x=job.steps.find(s=>s.number===a),y=job.steps.find(s=>s.number===b);ck("terminal","stage"+a+" before"+b,Date.parse(x.completed_at)<=Date.parse(y.started_at));}
 eq("terminal","one ART0 output",[provider.total_count,provider.artifacts.length,provider.provider_acquisition],[1,1,false]);const art=provider.artifacts[0];
 eq("terminal","artifact binding",[art.id,art.size_in_bytes,art.digest,art.expired,art.workflow_run.id,art.workflow_run.head_sha],[17936872470,2625312658,"sha256:bdc3083b3458bd5ed66e501152f42667418b37fe8241d3b84f740eb1d48cf1c8",false,52011149153,source]);
 eq("terminal","artifact name",art.name,"serotine90-source35-correlated-zero-prefix-nine-source-native-evidence-52011149153-1");
 const mods=M.targets.map(x=>x.module),eps=M.endpoints,old=Object.keys(M.retained_accepted_keys),all=[...old,...mods];
 eq("scope","9 modules /10 endpoints /143 args",[mods.length,eps.length,Object.values(M.audit_explicit_argument_counts).reduce((a,b)=>a+b,0)],[9,10,143]);
 ck("scope","37 old and9 fresh disjoint",old.length===37&&new Set(all).size===46);
 eq("scope","full ordered endpoint arities",eps.map(e=>M.audit_explicit_argument_counts[e]),[10,9,13,24,13,24,13,11,13,13]);
 eq("scope","explicit base-only mutation",id(E.manifest_raw.replace('"base_commit": "'+base+'"','"base_commit": null')).computed_git_blob,I.source_host_review.unbound_manifest);
 eq("scope","frozen bound CORE",[M.base_commit,M.restorer_source_git_blob],[base,I.source_host_review.core]);
 eq("scope","fixed complete scope",[M.expected_new_modules,M.expected_new_builds,M.expected_first_replays,M.expected_full_endpoints,M.expected_explicit_arguments,M.expected_retained_modules,M.expected_retained_products,M.expected_fresh_products,M.expected_final_products],[9,9,9,10,143,37,259,63,322]);
 eq("scope","bound source assembly and d109 overlay",[M.source_assembly_index,M.source_assembly_review_index,M.source_supplier_overlay],["f968d8276f33f3b24c5d2714b9e5c46087d7cb08","b5e1cc24cf991ddc2987d5bb337967eb0c4a7835","33919aabbe838df9ebf4587e8c2bc39e4e359255"]);
 eq("scope","future runtime fields remain null",M.current_runtime_authority,{source_commit:null,run_id:null,job_id:null,receipt:null,keys:null,ready:false});
 eq("scope","unchanged resources",M.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1});

 const pool={...I.retained_source_bodies,...Object.fromEntries(E.sources.map(x=>[x.module,x.body]))},G=M.source_graph,gm=new Map(G.map(x=>[x.module,x])),imports={};
 eq("source_graph","46 complete exact source bodies",sort(Object.keys(pool)),sort(all));eq("source_graph","46 custody nodes",sort(G.map(x=>x.module)),sort(all));
 let edges=0;for(const n of G){
  const b=pool[n.module],ri=id(b);eq("source_graph",n.module+" full Git/size",[ri.computed_git_blob,ri.bytes],[n.git_blob,n.bytes]);
  eq("source_graph",n.module+" actual canonical SHA",ri.sha256,R.source_modules_sha256[n.module]);
  const im=[...u0Mask(b).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  eq("source_graph",n.module+" literal imports",im,n.imports);imports[n.module]=im.filter(x=>x.startsWith("P196."));edges+=imports[n.module].length;
  ck("source_graph",n.module+" provided dependencies",imports[n.module].every(x=>gm.has(x)));
 }
 eq("source_graph","67 complete custody edges",edges,67);
 const reach=new Set(),stack=new Set();function visit(n){if(reach.has(n))return;if(stack.has(n))throw Error("Source cycle");stack.add(n);for(const x of imports[n]||[])visit(x);stack.delete(n);reach.add(n);}for(const m of mods)visit(m);
 eq("source_graph","39 mathematical closure nodes",sort([...reach]),sort(M.compile_closure));eq("source_graph","30 imported /7 unused old modules",[old.filter(x=>reach.has(x)).length,old.filter(x=>!reach.has(x)).length],[30,7]);
 for(const m of mods)eq("source_graph",m+" direct fresh edges",imports[m].filter(x=>mods.includes(x)),M.fresh_module_dependencies[m]);
 ck("source_graph","actual repaired d109 supplier",gm.get("P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput").git_blob.startsWith("d109976d"));
 const targets=new Map(M.targets.map(x=>[x.module,x]));
 for(const row of E.sources){
  const t=targets.get(row.module),ri=id(row.body);eq("interfaces",row.module+" full selected source",[ri.computed_git_blob,ri.bytes],[t.git_blob,t.bytes]);eq("interfaces",row.module+" accepted source pin",A.target_source_blobs[row.module],t.git_blob);
  for(const e of eps.filter(x=>x.startsWith(row.module+"."))){
   const h=M.audit_public_types[e];eq("interfaces",e+" literal full header",row.body.split(h+M.source_proof_delimiters[e]).length-1,1);
   const d=u0Decls(h+" := by\n  trivial\n")[0];eq("interfaces",e+" independently counted full arity",d.args.length,M.audit_explicit_argument_counts[e]);eq("interfaces",e+" exact endpoint name",d.name,e.slice(row.module.length+1));
  }
 }
 eq("interfaces","all complete public types",A.complete_source_public_types,M.audit_public_types);eq("interfaces","all complete result types",A.public_result_types,M.audit_result_types);eq("interfaces","all explicit arities",A.explicit_endpoint_argument_counts,M.audit_explicit_argument_counts);
 eq("interfaces","intake same full types/results/counts",[N.full_public_types,N.full_result_types,N.explicit_argument_counts],[M.audit_public_types,M.audit_result_types,M.audit_explicit_argument_counts]);
 const pins=N.protected_sources.files,dir="research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-native/";
 for(const t of M.targets){eq("checkout",t.module+" canonical source",pins[t.canonical_path].computed_git_blob,t.git_blob);eq("checkout",t.module+" checkpoint copy",pins[t.path].computed_git_blob,t.git_blob);}
 for(const [file,sha]of Object.entries(M.helper_blobs))eq("checkout","helper "+file,pins[dir+file].computed_git_blob,sha);
 eq("checkout","selected CORE",pins[dir+"restore_inputs.py"].computed_git_blob,M.restorer_source_git_blob);eq("checkout","bound manifest",pins[dir+"candidate-inputs.json"],id(E.manifest_raw));eq("checkout","selected workflow",pins[M.workflow_path].computed_git_blob,I.source_host_review.workflow);
 for(const [path,sha]of Object.entries(M.protected_control_sha256))eq("checkout","control "+path,pins[path].sha256,sha);
 for(const [m,p]of Object.entries(M.retained_source_pins))eq("checkout","retained source "+m,pins[p.path].computed_git_blob,p.git_blob);
 for(const p of M.retained_owner_pins)eq("checkout","retained owner "+p.path,pins[p.path].computed_git_blob,p.git_blob);
 const seven=m=>{const s=m.replaceAll(".","/");return ["lean/.lake/build/lib/lean/"+s+".olean","lean/.lake/build/lib/lean/"+s+".olean.hash","lean/.lake/build/lib/lean/"+s+".ilean","lean/.lake/build/lib/lean/"+s+".ilean.hash","lean/.lake/build/lib/lean/"+s+".trace","lean/.lake/build/ir/"+s+".c","lean/.lake/build/ir/"+s+".c.hash"];};
 const oldPaths=old.flatMap(seven),freshPaths=mods.flatMap(seven),finalPaths=[...oldPaths,...freshPaths];
 eq("products","259 installed protected paths",sort(Object.keys(N.installed_dependency_fingerprints)),sort(oldPaths));eq("products","63 fresh paths",sort(Object.keys(A.fresh_product_records)),sort(freshPaths));eq("products","63 fresh paths initially absent",sort(N.fresh_products_absent),sort(freshPaths));eq("products","322 exact final paths",sort(Object.keys(A.all322_product_fingerprints)),sort(finalPaths));ck("products","disjoint322 union",new Set(finalPaths).size===322);
 eq("products","all259 installed historical records",N.installed_original_product_records,M.retained_product_records);eq("products","all259 authority records",N.original_authority.product_records,M.retained_product_records);
 for(const p of oldPaths){
  const fp=N.installed_dependency_fingerprints[p],raw=M.retained_product_records[p];
  eq("protected",p+" lossless current fingerprint",A.all322_product_fingerprints[p],fp);
  eq("protected",p+" exact original bytes/SHA",[fp.bytes,fp.size,fp.sha256],[raw.bytes,raw.bytes,raw.sha256]);
  eq("protected",p+" installed identity",N.destinations[p].record,raw);
  ck("protected",p+" exact nanosecond integer tokens",["mtime_ns","ctime_ns"].every(k=>fp[k]&&typeof fp[k]==="object"&&fp[k].$p196_json_number==="unsafe-integer"&&/^\d+$/.test(fp[k].source)));
 }
 for(const p of freshPaths){
  const fp=A.all322_product_fingerprints[p],raw=A.fresh_product_records[p];eq("fresh",p+" raw record matches fingerprint",[fp.bytes,fp.size,fp.sha256],[raw.bytes,raw.bytes,raw.sha256]);
  ck("fresh",p+" valid original identity",Number.isSafeInteger(raw.bytes)&&raw.bytes>=0&&/^[a-f0-9]{40}$/.test(raw.computed_git_blob)&&/^[a-f0-9]{64}$/.test(raw.sha256));
 }
 eq("products","all322 before imported unchanged",F.all322_product_fingerprints_before,A.all322_product_fingerprints);eq("products","all322 after imported unchanged",F.all322_product_fingerprints_after,A.all322_product_fingerprints);
 eq("products","native preservation assertions",[A.all259_retained_bytes_and_stat_fingerprints_unchanged,A.all322_unchanged_across_full_imported_examples],[true,true]);
 const ledger={bytes:16516,computed_git_blob:"d0df78fd7bdc8be9ce4820b145f0f8ce7164e864",sha256:"3eb5c1fd0d2285abf697b863f7655aa23a99c2440d3dbbe65de3181b4d17dce6"},parentLedger={bytes:15176,computed_git_blob:"d567914abde94a738116606b441fc40bf328b689",sha256:"1b6a3a71be45b8428a6b7841085ff0df55a0563e8f731359eb156036f3543c7e"};
 eq("ledger","current whole identity",A.current_ledger,ledger);eq("ledger","whole imported before/after",[F.ledger_before,F.ledger_after],[ledger,ledger]);
 eq("ledger","parent whole identity across records",[A.genuine_parent_ledger,N.genuine_parent_ledger,M.genuine_parent_ledger,N.original_authority.genuine_parent_ledger],[parentLedger,parentLedger,parentLedger,parentLedger]);
 eq("ledger","retained37 descriptor keys",[A.retained_accepted_keys,N.accepted_module_keys,N.original_authority.accepted_module_keys],[M.retained_accepted_keys,M.retained_accepted_keys,M.retained_accepted_keys]);
 eq("ledger","Foundation stays absent",[A.foundation_key_present_in_current_ledger,N.foundation_key_present_in_genuine_ledger],[false,false]);
 eq("ledger","entire genuine ledger installed",N.destinations["lean/.lake/kernel-replay-ok.json"].record,parentLedger);
 ck("ledger","selected native exact whole-parent-plus-nine guard",I.current_core_source.includes('and ledger == {**parent["ledger"], **keys}')&&I.current_core_source.includes('not set(parent["ledger"]) & set(APPLICATION_MODULES)'));
 ck("ledger","selected native Foundation absence guard",I.current_core_source.includes('require(FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger,'));
 ck("ledger","selected native actual object/trace key",I.current_core_source.includes('h = hashlib.sha256(TOOLCHAIN.encode("utf-8"))')&&I.current_core_source.includes('h.update(regular_bytes(root, stem + ".olean"))')&&I.current_core_source.includes('h.update(regular_bytes(root, stem + ".trace"))'));
 ck("ledger","canonical same actual object/trace recipe",I.canonical_verifier_source.includes('h = hashlib.sha256(TOOLCHAIN.encode())')&&I.canonical_verifier_source.includes('with open(base + ".olean", "rb") as f:')&&I.canonical_verifier_source.includes('h.update(open(base + ".trace", "rb").read())'));

 const allowed=["Classical.choice","Quot.sound","propext"];
 eq("canonical","successful source/base/compiler",[R.status,R.mode,R.source_commit,R.base,R.toolchain,R.compiler_version],["passed","changed",source,base,"leanprover/lean4:v4.19.0",version]);eq("canonical","empty global errors",R.errors,[]);
 eq("canonical","same unchanged canonical verifier",R.verification_script_sha256,id(I.canonical_verifier_source).sha256);eq("canonical","same source validator",R.verification_support_sha256,{"lean_source.py":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"});
 eq("canonical","allowed standard axioms",R.allowed_axioms,allowed);eq("canonical","exact9 requested modules",R.requested_build_modules,sort(mods));eq("canonical","one audit project",R.requested_audit_projects,[M.registry_key]);
 for(const n of ["rules","build","kernel_replay","axioms"])eq("canonical","passed "+n,R.phases[n].status,"passed");
 eq("canonical","exact9 successful builds",[R.phases.build.returncode,R.phases.build.selected_module_count],[0,9]);
 const K=R.phases.kernel_replay;eq("canonical","9 FIRST / no unchanged or incomplete",[K.module_count,K.requested_replay_count,K.accepted_unchanged_count,K.incomplete_count,K.batch_size],[9,9,0,0,1]);eq("canonical","empty phase errors",[K.errors,R.phases.rules.errors,R.phases.axioms.errors],[[],[],[]]);eq("canonical","single-module replay batch",R.kernel_replay_batch_size,1);
 eq("canonical","current SAME-object keys",K.accepted_module_keys,A.accepted_module_keys);eq("canonical","exact9 accepted key modules",sort(Object.keys(A.accepted_module_keys)),sort(mods));
 for(const [m,k]of Object.entries(A.accepted_module_keys))ck("canonical",m+" key format",/^[a-f0-9]{64}$/.test(k));
 const ax=R.endpoint_audits[M.registry_key];eq("canonical","only selected project",Object.keys(R.endpoint_audits),[M.registry_key]);eq("canonical","complete requested endpoints",ax.requested,eps);eq("canonical","all10 observed endpoints",sort(Object.keys(ax.observed_axioms)),sort(eps));eq("canonical","complete accepted axiom records",A.full_source_endpoints,ax);
 for(const e of eps)ck("canonical",e+" only standard axioms",ax.observed_axioms[e].every(x=>allowed.includes(x)));
 eq("canonical","ten axiom audits",R.phases.axioms.endpoint_entries_checked,10);
 function pyJSON(x){if(Array.isArray(x))return "["+x.map(pyJSON).join(", ")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+": "+pyJSON(x[k])).join(", ")+"}";return JSON.stringify(x);}
 eq("canonical","actual complete source-tree digest",id(pyJSON({modules:R.source_modules_sha256,registry:R.registry_sha256,toolchain:R.toolchain})).sha256,R.source_tree_sha256);
 ck("canonical","exact success terminus",stdout.includes("ALL CHECKS PASSED (changed files only, against "+base+")"));ck("canonical","nine actual lean4checker FIRSTs",stdout.includes("9 module(s) re-checked by lean4checker")&&stdout.includes("[kernel replay] 9 module(s); 0 unchanged since lean4checker last accepted them; 9 to re-check"));
 const built=[...stdout.matchAll(/(?:Built|Building) (P196\.[A-Za-z0-9_.]+)/g)].map(x=>x[1]);eq("canonical","six visible Built messages in retained tail",built.length,6);ck("canonical","all visible Built messages fresh",built.every(x=>mods.includes(x)));
 eq("interfaces","nine complete source and audit bodies",[E.sources.length,E.audits.length],[9,9]);
 eq("imported","passed10 full examples, no compilation/replay",[F.source_commit,F.status,F.full_example_count,F.accepted_input_compilations,F.kernel_replay_invocations],[source,"ALL_TEN_FULL_IMPORTED_EXAMPLES_PASSED",10,0,0]);eq("imported","all complete input descriptors",F.inputs,M.imported_audit_inputs);eq("imported","nine actual commands",F.results.length,9);
 let examples=0,printed=0,empty=0;
 for(let n=0;n<9;n++){
  const inp=F.inputs[n],r=F.results[n],b=E.audits[n].body,ri=id(b);
  eq("imported","audit"+n+" exact complete body",ri,r.source);eq("imported","audit"+n+" selected input identity",[E.audits[n].module,ri.computed_git_blob,ri.bytes],[inp.module,inp.git_blob,inp.bytes]);
  eq("imported","audit"+n+" full endpoint binding",[r.module,r.source_git_blob,r.endpoints,r.explicit_arguments],[inp.module,inp.git_blob,inp.endpoints,inp.explicit_arguments]);eq("imported","audit"+n+" success",[r.returncode,r.timeout],[0,false]);
  eq("imported","audit"+n+" exact no-object-output command",r.command,["lake","env","lean","/home/runner/work/_temp/"+M.runtime+"-full-imported-audits/Audit"+n+".lean"]);
  eq("imported","audit"+n+" owned cleanup",[r.cleanup.parent_reaped,r.cleanup.group_absent,r.cleanup.output_pipe_complete,r.cleanup.kill_sent,r.cleanup.term_sent],[true,true,true,false,false]);
  const elapsed=typeof r.elapsed_seconds==="object"?Number(r.elapsed_seconds.source):r.elapsed_seconds;ck("imported","audit"+n+" observed within60s",elapsed>=0&&elapsed<60);
  if(r.log.bytes===0){empty++;eq("imported","audit"+n+" exact empty log",r.log,id(""));}else{printed++;ck("imported","audit"+n+" explicit axiom printing",/^#print axioms /m.test(b));}
  for(let j=0;j<inp.endpoints.length;j++){const e=inp.endpoints[j],h=M.audit_public_types[e].replace(/^theorem\s+\S+/,"example");eq("imported",e+" complete example header",inp.full_example_headers[j],h);eq("imported",e+" literal example once",b.split(h+inp.proof_delimiters[j]).length-1,1);ck("imported",e+" original endpoint applied",b.includes(e.split(".").pop()));examples++;}
 }
 eq("imported","10 examples /7 printed logs /2 empty",[examples,printed,empty],[10,7,2]);
 const O=N.original_authority,T=N.acquisition.transport,C=M.current_acquisition_carrier;
 eq("custody","same actual parent authority",O,A.original_authority);eq("custody","actual291 source/base/tree/run/job/attempt",[O.source_commit,O.base_commit,O.tree,O.run_id,O.job_id,O.attempt],[C.source_commit,C.base_commit,C.tree,C.run_id,C.job_id,C.attempt]);
 eq("custody","original291 prior independent admission",O.independent_acceptance,I.parent_actual_review.index);
 eq("custody","accepted37/259 parent",[O.status,O.retained_modules,O.retained_products],["ACCEPTED37_259_BYTE_AUTHENTICATED_WITH_GENUINE_LEDGER",37,259]);eq("custody","historical statistics separated",[O.historical252_before259_after_correspondence_verified,O.historical_stat_epochs_are_not_current_installation_stats],[true,true]);
 eq("custody","same complete original carrier record",O.outer,T);eq("custody","459 authenticated payloads /460 members",[T.payload_files,T.zip_files,T.raw_view_files,T.all_member_names_sizes_and_raw_identities_authenticated,T.complete_parent_retained],[459,460,460,true,true]);
 eq("custody","whole original291 size/digest",[T.archive.bytes,T.archive.sha256],[2513322042,"9136766243fc9d469f1cdc336c1486f8d63a832226f45cf85829a0a4fac75bee"]);eq("custody","exact archive/binding record",[T.archive,T.binding],[A.archive,C.binding]);
 eq("custody","bounded temporary inner raw view closed",[T.temporary_inner_closed_before_return,T.temporary_inner_materialization_only_for_raw_baseline],[true,true]);
 eq("custody","sole original291 acquisition",[N.acquisition.original291_acquisitions,N.acquisition.current_parent_acquisitions,A.original291_acquisitions,A.current_parent_acquisitions],[1,1,1,1]);
 for(const k of ["old_kernel_replays","old_source_compilations","historical_semantic_controller_calls","old_original_provider_acquisitions","original279_acquisitions","original285_acquisitions","separate_capsule_acquisitions","synthetic_ledger_entries"])eq("custody","zero "+k,A[k],0);
 for(const k of ["accepted_input_compilations","accepted_input_replays","historical_controller_calls","ledger_entries_synthesized","source_overwrites"])eq("custody","zero intake "+k,N[k],0);
 eq("custody","all accepted inputs",[N.compiled_only_inputs,N.retained_modules,N.retained_products,N.protected_products,N.installed_files_including_ledger],[0,37,259,259,260]);
 eq("custody","no original authority reexecution",[O.accepted_compilations,O.accepted_replays,O.historical_semantic_controller_calls,O.old_provider_acquisitions,O.synthetic_ledger_entries],[0,0,0,0,0]);
 const co=X.non_chunk_rows.find(x=>Object.hasOwn(x.value,"copied_files")).value;eq("custody","actual collector matches saved root",co,E.collector);
 eq("custody","484 payloads / complete291 / one intake",[co.copied_files,co.original291_complete_zip_retained,co.current_parent_acquisitions,co.original291_acquisitions],[484,true,1,1]);eq("custody","no missing / errors / diagnostics",[co.missing,co.custody_errors,co.unverified_diagnostic_files],[[],[],{}]);
 eq("custody","artifact-only current binding",co.binding,{bytes:150457,computed_git_blob:"6ed4bec5c7058f2bd9fc6b617378147270916901",sha256:"5345d24cb714fc9b54bf8e23bea70a9b3df9e9d2d674987c8d4f09bebda5d7d5"});eq("custody","collector not theorem acceptance",co.acceptance_claimed,false);
 for(const [k,s]of [["manifest",E.manifest_raw],["canonical_report",E.canonical_raw],["canonical_log",E.canonical_log],["full_imported_audits",E.imported_raw],["intake",E.intake_raw]])eq("receipt_binding",k+" exact raw identity",A[k],id(s));
 eq("receipt_binding","intake bound manifest",N.manifest,id(E.manifest_raw));eq("receipt_binding","actual acceptance exact scope",[A.status,A.source_commit,A.base_commit,A.new_builds,A.first_same_object_replays,A.full_source_audits,A.full_imported_examples,A.explicit_arguments],["NINE_FIRST_AND_TEN_FULL_STATEMENTS_ACCEPTED",source,base,9,9,10,10,143]);
 eq("compiler","three actual observations",sort(Object.keys(A.compiler_observations)),["after-native","before-acquisition","before-installation"]);
 for(const [phase,o]of Object.entries(A.compiler_observations)){eq("compiler",phase+" full stdout identity",o.stdout,id(version+"\n"));eq("compiler",phase+" passed /30s",[o.returncode,o.timeout_seconds],[0,30]);}
 eq("compiler","intake version",N.compiler_version_observation,version);eq("compiler","same installation observation",N.compiler_observation_record,A.compiler_observations["before-installation"]);eq("compiler","same pre-intake observation",N.acquisition.compiler_before_acquisition,A.compiler_observations["before-acquisition"]);
 const failures=rows.filter(x=>!x.pass);
 if(failures.length)return {schema:"p196-original295-independent-evidence-checks-v1",status:"FAIL_PRECHECK",checks:rows.length,failed:failures.length,failures,root_reproduction:"NOT_RUN",rows};
 const root=new Function(I.root_verifier_text+";return verifyNative295;")()(E);eq("root_reproduction","exact877 once",root,JSON.parse(I.root_checks_text));eq("root_reproduction","877 passed",root.passed,877);
 const bad=rows.filter(x=>!x.pass);
 return {schema:"p196-original295-independent-evidence-checks-v1",status:bad.length?"FAIL":"PASS_INDEPENDENT_ACTUAL_NATIVE_EVIDENCE",checks:rows.length,groups:[...new Set(rows.map(x=>x.group))].length,failed:bad.length,failures:bad,source_commit:source,base_commit:base,run_id:52011149153,job_id:160813593027,attempt:1,
 scope:{new_modules:9,builds:9,first_replays:9,full_endpoints:10,explicit_arguments:143,retained_modules:37,protected_products:259,fresh_products:63,final_modules:46,final_products:322,mathematical_source_nodes:39,custody_source_nodes:46,custody_edges:67},
 raw_recovery:{files:4,chunks:43,bytes:1993505,bom_positions:[1,546],original_log_unchanged:true},
 accepted_keys:A.accepted_module_keys,ledger:{parent:parentLedger,current:ledger,raw_bodies_independently_acquired:false,whole_parent_plus_nine_native_assertion:true,Foundation_absent:true},
 root_reproduction:{checks:877,exact:true,runs:1},qualifications:I.reviewer_scope,new_lean_execution:false,new_original_or_provider_acquisitions:0,ref_changes:0,rows};
}
