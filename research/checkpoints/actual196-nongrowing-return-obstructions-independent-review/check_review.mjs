
function task19Blocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).replace(/\n\n\/--[\s\S]*?\-\/\s*$/, "").trimEnd();
 return out;
}
function extractTask19(source,audit){
 const namespace="P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions";
 const declarations=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const publicDecls=declarations.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},argumentOrder={},argumentCounts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced parameter binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing theorem result separator");return names;
 }
 for(let i=0;i<publicDecls.length;i++){
  const d=publicDecls[i],name=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete public/audit declaration");
  const exampleStart=examples[i].index+examples[i][0].length,exampleEnd=audit.indexOf(":=",exampleStart);
  rawPublic[name]=source.slice(start,end);rawExpanded[name]=audit.slice(exampleStart,exampleEnd);
  fullPublic[name]=rawPublic[name].trim();fullExpanded[name]=rawExpanded[name].trim();
  argumentOrder[name]=binders(rawPublic[name]);argumentCounts[name]=argumentOrder[name].length;
  const proofEnd=i+1<examples.length?examples[i+1].index:audit.length,body=audit.slice(exampleEnd,proofEnd),m=/\bexact\s+([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing explicit imported caller");calls[name]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:task19Blocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,argument_order:argumentOrder,explicit_argument_counts:argumentCounts,calls,private_names:declarations.filter(x=>x[1]).map(x=>x[2])};
}


function checkTask19Inputs(I,H){
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 for(const[key,f]of Object.entries(I.files))ck("complete ordinary input "+key,typeof f.content==="string"&&eq(H(f.content),f.pin));
 ck("exact complete input boundary",Object.keys(I.files).length===14);
 ck("standard hash vectors",H("").sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"&&H("").git_blob==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"&&H("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 const s=I.files.source.content,a=I.files.audit.content,api=JSON.parse(I.files.api.content),oldApi=JSON.parse(I.files.original_api.content),X=extractTask19(s,a),old=extractTask19(I.files.original_source.content,a);
 const expectedNames=["admissible_one_five_twelve_fourth_ge_seven","no_admissible_into_eleven_eighteen","actual196_one_five_twelve_fourth_ge_seven","actual196_eleven_eighteen_impossible","actual196_two_eleven_nine_incoming"].map(n=>X.namespace+"."+n);
 ck("exact five current public endpoints",eq(X.public_names,expectedNames)&&X.example_count===5&&api.full_type_count===5&&api.full_endpoint_count===5&&api.explicit_imported_types===5);
 ck("exact eighteen private declarations",X.private_names.length===18&&Object.keys(X.blocks).length===23);
 ck("exact source module namespace",s.includes("namespace "+X.namespace+"\n")&&s.endsWith("end "+X.namespace+"\n")&&api.module===X.namespace);
 ck("only accepted Foundation and Prefix imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("one imported audit module",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[X.namespace]));
 ck("autoImplicit and async disabled",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
 ck("no axioms or proof placeholders",!/\b(?:sorry|admit)\b|^(?:axiom|opaque|unsafe|partial)\b/m.test(s+"\n"+a));
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
  ck("complete reconstructed "+field,eq(X[field],api[field]));
  ck("minimal repair preserves "+field,eq(X[field],old[field]));
 }
 ck("complete source and imported types identical",eq(X.full_public_types,X.full_expanded_types)&&eq(X.raw_public_types,X.raw_expanded_types));
 ck("exact explicit caller count map",eq(X.explicit_argument_counts,api.explicit_argument_counts)&&eq(Object.values(X.explicit_argument_counts),[7,6,8,7,8]));
 ck("exact explicit parameter order",eq(X.argument_order,api.argument_order));
 for(const n of X.public_names)ck("full explicit imported caller "+n,X.calls[n].endpoint===n&&eq(X.calls[n].args,X.argument_order[n]));
 ck("raw UTF8 type byte vector",eq(X.public_names.map(n=>H(X.raw_public_types[n]).bytes),[197,147,211,165,1125]));
 ck("trimmed UTF8 type byte vector",eq(X.public_names.map(n=>H(X.full_public_types[n]).bytes),[191,141,205,159,1119]));
 ck("actual source and audit API pins",eq(H(s),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob})&&eq(H(a),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));
 ck("API changes only current source pins",eq({...oldApi,source:api.source},api));
 const repair=JSON.parse(I.files.repair.content),before="  norm_num at hcentral\n",after="  omega\n",oldSource=I.files.original_source.content;
 ck("one exact requested tactic correction",oldSource.split(before).length===2&&oldSource.replace(before,after)===s&&!s.includes("norm_num"));
 ck("complete repair before and after pins",eq(repair.before,H(oldSource))&&eq(repair.after,H(s))&&eq(repair.audit,H(a))&&eq(repair.frame,{before,after}));
 ck("repair deletes exactly15 UTF8 bytes",H(oldSource).bytes-H(s).bytes===15&&H(s).bytes===16657&&H(a).bytes===2802);
 ck("all five public proof bodies unchanged",X.public_names.every(n=>X.blocks[n.slice(X.namespace.length+1)]===old.blocks[n.slice(X.namespace.length+1)]));
 ck("only central parity declaration changes",eq(Object.keys(X.blocks).filter(n=>X.blocks[n]!==old.blocks[n]),["two_eleven_nine_width_six"]));
 const donor=task19Blocks(I.files.helper_donor.content),scalar=task19Blocks(I.files.scalar_donor.content),failed=task19Blocks(I.files.failed_draft.content);
 const helpers=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","growing_head_small","ng_zero_zero","canonical_clock_width_upper","actual_positive_clock","high_transition"];
 for(const name of helpers)ck("literal utility donor "+name,X.blocks[name]===donor[name]);
 ck("literal Root one-five second scalar",X.blocks.one_five_second_scalar===scalar.one_five_second_scalar);
 for(const name of ["one_five_twelve_third_scalar","two_eleven_growing_second_scalar"])ck("valid scalar from excluded draft "+name,X.blocks[name]===failed[name]);
 ck("failed universal conclusions not imported",!s.includes("FiveSevenNongrowingSelection")&&!s.includes("profileB")&&!s.includes("profileG"));
 for(const [key,dep]of [["foundation",api.dependencies.direct_imports[0]],["prefix",api.dependencies.direct_imports[1]],["helper_donor",api.dependencies.literal_private_helpers],["scalar_donor",api.dependencies.literal_second_scalar],["failed_draft",api.dependencies.failed_draft_provenance]])ck("complete dependency authority "+key,eq(H(I.files[key].content),dep.hash)&&I.files[key].origin.commit===dep.ref&&I.files[key].origin.path===dep.path);
 const lower=X.blocks.admissible_one_five_twelve_fourth_ge_seven,ng=X.blocks.nongrowing_two_eleven_nine_profile,actual=X.blocks.actual196_two_eleven_nine_incoming,parity=X.blocks.two_eleven_nine_width_six;
 ck("lower bound keeps same reflected ports",["let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)","have hp2 := one_five_twelve_third_scalar","have hright : 7 ≤ (8+9*b+c)%10"].every(t=>lower.includes(t)));
 ck("lower bound uses accepted nongrowth exclusion",lower.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"));
 ck("central parity binds index2 and uses omega",parity.includes("have hcentral := ha.2.2.2.2 2")&&parity.includes("rw [h2] at hcentral\n  omega"));
 ck("both third wrap rows retained",X.blocks.two_eleven_nine_third_scalar.includes("x = 9+5*a ∧ b = 1")&&ng.includes("[1,5,9+5*s,x]")&&ng.includes("change p 2 = 9+5*carry p 3 at hp2"));
 ck("fourth scalar witnesses use same carry array",ng.includes("⟨carry p 3,p 3,carry p 4,carry p (W-4)")&&ng.includes("a = (x+s)/10 ∧ 1 = (x+b)/10")&&ng.includes("nextColumns p W 3+10*(a+1) = 2*x+s+b"));
 ck("final lift selects one canonical predecessor",(actual.match(/actual_predecessor k W d hk hcanon hW/g)||[]).length===1&&actual.includes("obtain ⟨p,L,hcanP,haP,hL4,hnextP,hjoinP⟩"));
 ck("growing width guard uses target central parity",actual.indexOf("have hW6")<actual.indexOf("have hng")&&actual.includes("have hLW : L+1 = W")&&actual.includes("have hL5 : 5 ≤ L := by omega"));
 ck("growing exclusion invokes same ACTUAL predecessor",actual.includes("exact actual196_eleven_eighteen_impossible (k-1) L p hcanP hL5 hp0 hp1")&&!actual.includes("exact no_admissible_into_eleven_eighteen"));
 ck("nongrowing width and original join retained",actual.includes("have hLW : L = W")&&actual.includes("subst L")&&actual.includes("hcanP,haP,hng,hnextP,hjoinP")&&actual.includes("simpa only [hjoinP 3 (by omega)] using he"));
 const T=X.full_public_types[X.namespace+".actual196_two_eleven_nine_incoming"];
 ck("full output retains strict clock and canonical width",T.includes("6 ≤ W ∧ 0 < k ∧ (k-1) < k")&&T.includes("Canonical (orbit 196 (k-1)) p W")&&T.includes("Admissible W (columnSum p W)")&&T.includes("nextWidth (columnSum p W) W = W"));
 ck("full output keeps all-column join and carry histories",T.includes("∀ i : Nat, i < W")&&T.includes("nextColumns (columnSum p W) W i = columnSum d W i")&&T.includes("[0,0,0,s,a]")&&T.includes("[0,0,1,1,b]"));
 ck("full output keeps all fourth-cell equations",T.includes("a = (x+s)/10 ∧ 1 = (x+b)/10")&&T.includes("columnSum d W 3+10*(a+1) = 2*x+s+b"));
 ck("native-pending source/API qualification",api.native_acceptance===false&&api.source_status==="SOURCE_ONLY_UNCOMPILED"&&s.includes("SOURCE_ONLY_UNCOMPILED"));
 const found=I.files.foundation.content,prefix=I.files.prefix.content;
 ck("accepted central parity interface",found.includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
 ck("accepted growing boundary interface",found.includes("nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"));
 ck("accepted no-overflow outer interface",prefix.includes("theorem no_overflow_outer_ge_two"));
 ck("pinned Std-only tactic boundary",I.files.toolchain.content==="leanprover/lean4:v4.19.0\n"&&/^import Std$/m.test(found)&&!/^import Mathlib/m.test(found+"\n"+prefix));
 return {schema:"p196-task19-genuine-source-api-checks-v1",passed:checks.length,failed:0,checks,full_endpoint_count:5,explicit_imported_types:5,maps:{full_public_types:X.full_public_types,full_expanded_types:X.full_expanded_types,raw_public_types:X.raw_public_types,raw_expanded_types:X.raw_expanded_types},explicit_argument_counts:X.explicit_argument_counts,argument_order:X.argument_order,raw_type_bytes:[197,147,211,165,1125],trimmed_type_bytes:[191,141,205,159,1119],new_scalar_enumerations:0,native_processes:0,original_requests:0,qualification:"Independent complete source/type/caller/provenance checks. Mathematical conclusions are separately justified in the review findings. No Lean execution or repeated author scalar enumeration is included."};
}
export {extractTask19,checkTask19Inputs};
