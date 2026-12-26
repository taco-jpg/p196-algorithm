(function(input){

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


function imports(s){return [...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function splitHeader(header){
 const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);if(!lead)throw Error("not theorem");
 const names=[];let i=lead[0].length;
 while(i<header.length){
  while(/\s/.test(header[i]||""))i++;
  if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim(),binder_prefix:header.slice(0,i)};
  if(header[i]!=="(")throw Error("unexpected binder at "+i+" "+header.slice(i,i+40));
  let start=++i,depth=1;
  for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
  if(depth)throw Error("unbalanced binder");
  const body=header.slice(start,i-1),colon=body.indexOf(":");if(colon<1)throw Error("binder type");
  names.push(...body.slice(0,colon).trim().split(/\s+/));
 }
 throw Error("no result");
}
function epModule(e,a){return e.module||((e.name||"").includes(".")?e.name.slice(0,e.name.lastIndexOf(".")):a.module);}
function endpointsFor(a,module){
 return (a.endpoints||a.public_endpoints||[]).filter(e=>epModule(e,a)===module).map(e=>{
  const header=e.full_public_type||e.header;
  const p=splitHeader(header),count=e.explicit_argument_count??e.arity??(typeof e.explicit_arguments==="number"?e.explicit_arguments:undefined);
  const suppliedArgs=e.argument_order||e.args||(Array.isArray(e.explicit_arguments)?e.explicit_arguments:undefined);
  if(count!==undefined&&count!==p.args.length)throw Error("API count "+p.name);
  if(suppliedArgs&&JSON.stringify(suppliedArgs)!==JSON.stringify(p.args))throw Error("API args "+p.name);
  return {name:p.name,qualified:module+"."+p.name,header,args:p.args,arity:p.args.length,result:p.result};
 });
}
function statement(s,name){
 const mark="theorem "+name;const start=s.indexOf(mark),end=s.indexOf(" := by",start);if(start<0||end<0)throw Error(name);
 return s.slice(start,end);
}
function containsLiteral(v,s){if(typeof v==="string")return v===s; if(Array.isArray(v))return v.some(x=>containsLiteral(x,s));if(v&&typeof v==="object")return Object.values(v).some(x=>containsLiteral(x,s));return false;}
function topDecl(s,n){
 const m=new RegExp("^(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive) "+n+"\\b","m").exec(s);
 if(!m)throw Error("missing declaration "+n);
 const r=s.slice(m.index),e=/\n(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|#print|#check|end)\b/.exec(r);
 return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();
}


const checks=[];
function check(name,ok,detail=null){if(!ok)throw Error(name);checks.push({name,pass:true,detail});}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function containsText(v,s){if(typeof v==="string")return v.includes(s);if(Array.isArray(v))return v.some(x=>containsText(x,s));if(v&&typeof v==="object")return Object.values(v).some(x=>containsText(x,s));return false;}
function sorted(xs){return [...xs].sort();}
function verifyJournal(j){let stages=0,spans=0;for(const f of j.files){
 if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("journal endpoints "+f.filename);
 let s=f.before;for(const st of f.stages){
  if(gitBlob(s)!==st.before_git_blob)throw Error("stage before "+st.name);
  for(const p of [...st.spans].reverse()){if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("forward position");s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);}
  if(gitBlob(s)!==st.after_git_blob)throw Error("stage after");stages++;spans+=st.spans.length;
 }if(s!==f.after)throw Error("whole forward");
 for(const st of [...f.stages].reverse()){
  for(const p of [...st.spans].reverse()){
   const at=p.offset+st.spans.filter(q=>q.offset<p.offset).reduce((n,q)=>n+q.after.length-q.before.length,0);
   if(s.slice(at,at+p.after.length)!==p.after)throw Error("reverse position");s=s.slice(0,at)+p.before+s.slice(at+p.after.length);
  }if(gitBlob(s)!==st.before_git_blob)throw Error("reverse identity");
 }if(s!==f.before)throw Error("whole reverse");
}return {files:j.files.length,stages,spans};}
const I=input.inventory,T=input.types,A=input.audits,C=input.closure,P=input.provenance,B=input.baseline,M=input.historical_manifest,D=input.blobs,rows=I.source_inventory;
check("All immutable input Git identities",Object.entries(D).every(([sha,s])=>gitBlob(s)===sha),Object.keys(D).length);
check("Historical ten inventory and manifest remain exact",same(JSON.parse(D["60af04ef31ebe59aece48507e3bfe2f6c9f8091b"]),B)&&same(JSON.parse(D["bc0c551f221acab32e22baf1355ac87c9db1d47a"]),M));
for(const [role,obj]of Object.entries({inventory:I,full_types:T,audits:A,closure:C,provenance:P,metadata_inverse:input.metadata_inverse})){
 const r=input.records[role];check("Exact authored body "+role,gitBlob(input.encoded[role])===r.git_blob&&utf8(input.encoded[role]).length===r.utf8_bytes&&same(JSON.parse(input.encoded[role]),obj));
}
check("Inactive base and zero runtime/ref actions",I.base_commit===null&&I.proof_source_changes_authored_in_inventory===0&&I.imported_audit_changes===0&&Object.values(I.actions).every(x=>x===0)&&I.native_fit_claimed===false);
check("Eighteen unique ordered roots",rows.length===18&&new Set(rows.map(r=>r.module)).size===18&&rows.every((r,i)=>r.ordinal===i));
check("Original ten order retained",same(rows.slice(0,10).map(r=>r.module),B.source_inventory.map(r=>r.module)));
check("Exact eight appended roots",same(rows.slice(10).map(r=>r.module.split(".").pop()),["ZeroGapTenFourEighteenNineFourIncomingReturn","ZeroGapActualTenFourEighteenNineFourIncomingReturn","ZeroGapTenThirteenIncomingProfiles","ZeroGapTenFourEighteenNineFifthColumnReturn","ZeroGapActualTenFourEighteenNineFifthColumnReturn","ZeroGapTenFourEighteenNineSixthColumnReturn","ZeroGapTenFourEighteenNineFiniteControls","ZeroGapTenFourEighteenNineIncomingNumeric"]));
let epcount=0,argcount=0,defcount=0,auditbytes=0;
for(const r of rows){
 const s=D[r.source_git_blob],api=JSON.parse(D[r.api_git_blob]),audit=D[r.full_audit.git_blob],eps=endpointsFor(api,r.module);
 check("Source/path/import identity "+r.ordinal,utf8(s).length===r.source_utf8_bytes&&r.canonical_path==="lean/"+r.module.replace(/\./g,"/")+".lean"&&same(imports(s),r.direct_imports)&&Object.entries(r.effective_current_import_source_pins).every(([m,p])=>C.source_nodes.some(n=>n.module===m&&n.source_git_blob===p)));
 check("Full API/source declaration/binder order "+r.ordinal,same(eps,r.endpoints)&&r.endpoints.every(e=>s.split(e.header+" := by").length===2&&same(splitHeader(e.header).args,e.args)&&e.arity===e.args.length&&e.result===splitHeader(e.header).result));
 check("Public theorem and printed-axiom selection "+r.ordinal,same([...s.matchAll(/^theorem ([A-Za-z0-9_']+)/gm)].map(m=>m[1]),r.endpoints.map(e=>e.name))&&same([...s.matchAll(/^#print axioms ([^\r\n]+)/gm)].map(m=>m[1].trim()),r.source_prints)&&r.source_prints.length===r.endpoints.length&&r.source_prints.every((n,i)=>n===r.endpoints[i].qualified||n===r.endpoints[i].name));
 const compact=audit.replace(/\s+/g," ");
 check("Full imported audit headers and unspecialized calls "+r.ordinal,utf8(audit).length===r.full_audit.utf8_bytes&&same(imports(audit),[r.module])&&[...audit.matchAll(/^example(?:\s|:)/gm)].length===eps.length&&eps.every(e=>{const head=e.header.replace(/^theorem [A-Za-z0-9_'.]+/,"example"),args=e.args.length?" "+e.args.join(" "):"";return audit.split(head+" := by").length===2&&(compact.includes("exact "+e.qualified+args)||compact.includes("exact "+e.name+args));}));
 let ts;try{ts=JSON.parse(D[r.full_types_snapshot_git_blob]);}catch{ts=D[r.full_types_snapshot_git_blob];}
 check("Complete literal type/result snapshots "+r.ordinal,eps.every((e,i)=>(typeof ts==="string"?ts.includes(e.header):containsLiteral(ts,e.header))&&T.public_types[r.module][i]===e.header&&T.result_types[r.module][i]===e.result)&&same(T.argument_names[r.module],eps.map(e=>e.args)));
 const defs=T.full_support_definitions.filter(d=>d.module===r.module),names=[...s.matchAll(/^(?:noncomputable )?(?:def|abbrev|structure|inductive) ([A-Za-z0-9_']+)\b/gm)].map(m=>m[1]);
 check("Nonempty complete public support definitions "+r.ordinal,same(defs.map(d=>d.name),names)&&defs.every(d=>d.definition.length>10&&d.definition===topDecl(s,d.name)&&containsText(api,d.definition))&&same(names,r.public_support_definition_names));
 const plain=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("Ordinary pending source and audit "+r.ordinal,!/\bsorry\b|\badmit\b|\bnative_decide\b|^(?:unsafe|axiom|elab)\b/m.test(plain)&&!/\bsorry\b|\badmit\b|\bnative_decide\b/.test(audit)&&r.first_kernel_replay==="PENDING"&&r.native_acceptance===false);
 epcount+=eps.length;argcount+=eps.reduce((n,e)=>n+e.arity,0);defcount+=defs.length;auditbytes+=utf8(audit).length;
}

check("Derived29 endpoints321 arguments44 definitions",epcount===29&&argcount===321&&defcount===44);
check("Exact argument vector with closed0/0",same(I.source_argument_order,[13,10,10,12,9,9,23,10,10,6,11,23,10,10,8,23,10,10,5,5,8,23,10,10,23,0,0,10,10]));
check("All18 audit bodies remain byte-exact",A.records.length===18&&A.full_examples===29&&A.explicit_arguments===321&&A.records.every((r,i)=>r.module===rows[i].module&&r.source===D[r.git_blob]&&r.git_blob===rows[i].full_audit.git_blob));
check("Closed controls retain full45/25 output fields",same(A.closed_zero_argument_endpoints.map(x=>x.output_fields),[45,25])&&rows[16].endpoints.every(e=>e.args.length===0&&e.header.startsWith("theorem "+e.name+" :\n")));
check("Changed seed explicitly misses target104189",I.controls_scope.changed_seed_is_not_a_104189_control===true&&same(I.controls_scope.specified_change_target_prefix,[10,4,18,8])&&I.controls_scope.no_actual196_occurrence_claim===true);
check("Exactly3 accepted imports and21 project nodes",C.source_nodes.length===21&&C.actual_old_count===3&&same(sorted(C.actual_old_imports),sorted(Object.keys(M.imported_dependencies)))&&same(C.standard_imports,["Std"]));
const nodes=Object.fromEntries(C.source_nodes.map(n=>[n.module,n]));
check("Complete source-derived project graph",C.source_nodes.every(n=>n.source_utf8_bytes===utf8(D[n.source_git_blob]).length&&same(n.direct_imports,imports(D[n.source_git_blob]))&&same(n.project_imports,n.direct_imports.filter(m=>m.startsWith("P196.")))&&n.project_imports.every(m=>nodes[m])));
const seen=new Set(),active=new Set(),topo=[];
function visit(m){if(seen.has(m))return;if(active.has(m))throw Error("cycle");active.add(m);nodes[m].project_imports.forEach(visit);active.delete(m);seen.add(m);topo.push(m);}
rows.forEach(r=>visit(r.module));
check("Exact acyclic dependency order",same(topo,C.topological_project_order)&&same(C.target_topological_order,rows.map(r=>r.module)));
for(const r of rows){const ds=new Set();function walk(m){for(const d of nodes[m].project_imports)if(!ds.has(d)){ds.add(d);walk(d);}}walk(r.module);if(!same(topo.filter(m=>ds.has(m)),C.target_transitive_project_dependencies[r.module]))throw Error("transitive "+r.ordinal);}
check("All18 transitive closures independently traversed",true);
const hist=C.historical_restoration_scope;
check("Exact historical45 module/key/authority maps",hist.modules.length===45&&same(hist.accepted_keys,M.accepted_dependencies)&&same(hist.dependency_donors,M.dependency_donors)&&same(hist.acceptance_authorities,M.acceptance_authorities));
check("Exact24 owner identities and42 retained module order",same(hist.ownership_files,M.ownership_files)&&same(hist.ownership_file_blobs,M.ownership_file_blobs)&&same(hist.ownership_file_donors,M.ownership_file_donors)&&same(hist.retained_not_imported_modules,M.retained_not_imported_modules)&&M.retained_not_imported_modules.length===42&&M.ownership_files.length===24);
check("Foundation absence and genuine ledger remain historical",same(hist.known_absent_accepted_ledger_keys,M.known_absent_accepted_ledger_keys)&&same(hist.additional_ledger_membership,M.additional_ledger_membership)&&same(hist.old_live_ledger_pin,M.donors[0].ledger_pin)&&M.donors[0].ledger_pin.bytes===7514);
check("Exact reuse3/build15/FIRST18 partition",same(I.build_plan.reuse_ordinals,[2,3,9])&&same(rows.filter(r=>r.compiled_reuse).map(r=>r.ordinal),[2,3,9])&&rows.filter(r=>r.current_build_required).length===15&&I.build_plan.first_replay_ordinals.length===18);
check("Reuse imports exclude both repaired modules",C.reuse_dependency_safety.length===3&&C.reuse_dependency_safety.every(r=>r.transitive_dependencies.every(m=>C.actual_old_imports.includes(m)||[2,3,9].some(i=>rows[i].module===m))&&r.depends_on_current_repair===false));
check("Derived315old21reused336before441final product counts",I.scope.old_products===45*7&&I.scope.reused_pending_products===3*7&&I.scope.protected_products_before_build===315+21&&I.scope.target_products===18*7&&I.scope.final_products===315+18*7&&I.scope.remaining_builds===15&&I.scope.first_kernel_replays===18);
check("Unknown original object hashes and replay keys stay NULL",I.build_plan.individual_reused_product_pins===null&&I.build_plan.replayed_module_keys===null&&P.reusable_compilations.every(r=>r.individual_product_identities===null&&r.same_object_replay_key===null&&r.first_official_replay==="PENDING"));
check("Actual215 locator preserved verbatim structurally",same(P.original215,JSON.parse(D[P.original215_locator_git_blob]))&&P.original215.completed_first_replays===0&&same(P.original215.successful_compilation_candidates.map(x=>x.source),[rows[2].source_git_blob,rows[3].source_git_blob]));
check("Actual223 historical source/report identities preserved",same(P.original223.historical_target_source_pins,Object.fromEntries(B.source_inventory.map(r=>[r.module,r.source_git_blob])))&&P.original223.raw_report_identity.computed_git_blob==="ed218cf939dc601c3ec840ef2ee68fa2f8555072"&&P.original223.artifact.id===17901211101&&P.original223.artifact.acquired===false&&P.original223.first_official_replays===0&&P.original223.raw_binding_identity===null&&P.original223.raw_ledger_identity===null);
check("Two selected repairs distinct from original producers",same(P.current_dependency_replacements.map(x=>x.current_source_git_blob),[rows[0].source_git_blob,rows[6].source_git_blob])&&rows[0].source_git_blob==="664565342f2e866ed8baae5ecfdd45bd2e8277a3"&&rows[6].source_git_blob==="5207a3b59edc247497c92b80195729de356335ed");
for(const i of [0,6]){const old=D[B.source_inventory[i].source_git_blob],r=rows[i];check("Repaired source full public preservation "+i,r.endpoints.every(e=>old.includes(e.header+" := by"))&&T.full_support_definitions.filter(d=>d.module===r.module).every(d=>topDecl(old,d.name)===d.definition)&&r.full_audit.git_blob===B.source_inventory[i].full_audit.git_blob);}
check("Other original8 source bodies are unchanged",rows.slice(0,10).every((r,i)=>[0,6].includes(i)||r.source_git_blob===B.source_inventory[i].source_git_blob));
const md=verifyJournal(input.metadata_inverse);
check("Six metadata files and10 full inverse stages",same(md,{files:6,stages:10,spans:10})&&input.metadata_inverse.source_changes===0&&input.metadata_inverse.audit_changes===0&&input.metadata_inverse.header_changes===0);
for(const f of input.metadata_inverse.files){const a=JSON.parse(f.before),b=JSON.parse(f.after),eps=x=>(x.public_endpoints||x.endpoints||[]).map(e=>e.header||e.full_public_type);if(!same(eps(a),eps(b)))throw Error("metadata header "+f.filename);}
check("Every metadata public header unchanged",true);
const ret=JSON.parse(D[rows[7].api_git_blob]),raw=JSON.parse(D[rows[10].api_git_blob]),num=JSON.parse(D[rows[11].api_git_blob]),fifth=JSON.parse(D[rows[13].api_git_blob]),nf=JSON.parse(D[rows[14].api_git_blob]);
check("Current Clock and full API/type chain aligned",ret.external_project_closure[7].source_git_blob===rows[6].source_git_blob&&ret.imported_support_definitions[5].source_git_blob===rows[6].source_git_blob&&ret.full_literal_types===rows[7].full_types_snapshot_git_blob&&raw.dependencies[2].source===rows[6].source_git_blob&&num.dependencies[3].source_git_blob===rows[6].source_git_blob&&num.dependencies[0].api_git_blob===rows[10].api_git_blob&&fifth.dependencies[1].api_git_blob===rows[10].api_git_blob&&nf.dependencies[0].full_api===rows[11].api_git_blob&&nf.dependencies[1].full_api===rows[13].api_git_blob);
check("HistoricalClock peer not relabeled as current proof peer",ret.external_project_closure[7].peer_index===null&&ret.external_project_closure[7].historical_source_git_blob==="f4de3950ad419966cf4a3fd31883364412727d14"&&I.current_clock_repair_independent_index==="49bf2677258487dc8b3574186ccb1cf3022db394");
check("Resource policy unchanged",same(I.inherited_resources_unchanged,M.resource_limits));
const cr=verifyJournal(input.creation_inverse);
check("Seven complete package creation inverses",same(cr,{files:7,stages:7,spans:7}));
return {schema:"p196-eighteen-incoming-inventory-author-checks-v1",status:"PASS_SOURCE_ONLY",checks:checks.length,results:checks,derived:{modules:18,full_endpoints:epcount,explicit_arguments:argcount,support_definitions:defcount,audit_files:18,audit_bytes:auditbytes,project_nodes:21,old_imports:3,reused_modules:3,remaining_builds:15,first_replays:18,before_products:336,final_products:441,metadata_inverse:md,creation_inverse:cr},execution:{javascript_source_checks:true,lean:0,python:0,native:0,original_provider_acquisitions:0,refs:0,scalar_census:0}};
})