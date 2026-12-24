
const r=load("prefix1741315_saved_result"),S=r.states,H=Function(load("standard_sha256_source_verifier_js")+";return sha256;")();
if(r.status!=="EMPTY_EXACT_PREFIX_RELAXATION"||S.length!==17||S[16].length)throw Error("saved result");
const ns="N228RootPrefix1741315",mod="P196."+ns;
const hdr="namespace "+ns+"\nopen N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\nopen N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate\nopen N76LiteralBridge MovingWall N76CycleLift\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
const files={},chunks=[],ep={};
files.Data="import Init\n\nnamespace "+ns+"\n"+S.map((s,t)=>"def prefixes"+t+" : List (List Nat) := "+JSON.stringify(s)+"\n").join("\n")+"\nend "+ns+"\n";
for(const start of [0,4,8,12]){
 const name="Phase"+String(start).padStart(2,"0");
 let b=(start===0?"import "+mod+".Data\nimport P196.N152CarrySeparation.ShortRenewalGate\nimport P196.N76LiteralBridge.PeriodicAdapter\n":"import "+mod+".Phase"+String(start-4).padStart(2,"0")+"\n")+"\n"+hdr;
 for(let t=start;t<start+4;t++){
  const C=[];for(let q=0;q<S[t].length;q+=24)C.push(S[t].slice(q,q+24));
  chunks.push({phase:t,source_rows:S[t].length,target_rows:S[t+1].length,pieces:C});
  const typ=(s)=>"stepCheck (tableFrame "+t+") "+s+" prefixes"+(t+1)+" = true";
  if(C.length===1)b+="theorem checked"+t+" : "+typ("prefixes"+t)+" := by\n  decide +kernel\n\n";
  else{
   const names=[],proofs=[];
   C.forEach((c,i)=>{const n="source"+t+"_"+i,p="checked"+t+"_"+i;names.push(n);proofs.push(p);b+="private def "+n+" : List (List Nat) := "+JSON.stringify(c)+"\n\nprivate theorem "+p+" : "+typ(n)+" := by\n  decide +kernel\n\n";});
   let join=names[0],w=proofs[0];for(let i=1;i<C.length;i++){join="("+join+" ++ "+names[i]+")";w="(And.intro "+w+" "+proofs[i]+")";}
   b+="theorem checked"+t+" : "+typ("prefixes"+t)+" := by\n  change "+typ(join)+"\n  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using "+w+"\n\n";
  }
  b+="theorem step"+t+" (Q Z : List Nat) (hE : Accept (tableFrame "+t+") Q Z)\n    (hp : HasPrefix prefixes"+t+" Q) : HasPrefix prefixes"+(t+1)+" Z :=\n  transfer (tableFrame "+t+") prefixes"+t+" prefixes"+(t+1)+" Q Z\n    (by decide) (by decide) (by decide) checked"+t+" hp hE\n\n";
  ep[ns+".checked"+t]=mod+"."+name;
 }
 for(let t=start;t<start+4;t++)b+="#print axioms checked"+t+"\n";
 files[name]=b+"end "+ns+"\n";
}
let basic=load("prefix174131418_source");basic=basic.slice(basic.indexOf("theorem no_literal_twenty_three"));
basic=basic.split("\n").filter(l=>!/^  have h(17|18|19|20|21|22|23) :=/.test(l)&&l!=="#print axioms indexed0").join("\n");
basic=basic.replaceAll("N228RootPrefix174131418",ns).replaceAll("N228RootPrefix1741359.","").replaceAll("[17,4,13,14,18]","[17,4,13,15]").replaceAll("no_literal_twenty_three","no_literal_sixteen").replaceAll("no_original_twenty_three","no_original_sixteen").replaceAll("first228_no_prefix174131418","first228_no_prefix1741315").replaceAll("t < 23","t < 16").replaceAll(":= h23",":= h16");
files.Basic="import "+mod+".Phase12\n\n"+hdr+basic;
for(const n of ["no_literal_sixteen","no_original_sixteen","first228_no_prefix1741315"])ep[ns+"."+n]=mod+".Basic";
const rows=Object.entries(files).map(([n,s])=>({module:mod+"."+n,path:"P196/"+ns+"/"+n+".lean",sha256:H(s),imports:[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1])}));
const assembly={schema:"p196-saved-prefix-partition-v1",saved_result_sha256:H(load("prefix1741315_saved_result_text")),counts:r.counts,chunks,total_source_rows:306,kernel_checks:chunks.reduce((a,x)=>a+x.pieces.length,0),maximum_source_rows_per_check:24,target_families_unchanged:true,association:"Explicit left-parenthesized append and matching left-nested And.",method:"Direct kernel stepCheck over each immutable saved source chunk and full saved target; no transition/index recomputation.",transition_evaluations_by_generator:0};
const manifest={schema:"p196-prepared-original-prefix-proof-v1",status:"PREPARED_NOT_COMPILED",namespace:ns,scope:"For every original First228 Q and independent k:Fin3, Q(76*k.val) cannot begin [17,4,13,15], with arbitrary remaining physical tail. Sixteen actual opening edges; no width/fifth/equal-root premise.",sources:rows,endpoint_modules:ep,saved_result_sha256:assembly.saved_result_sha256,assembly_sha256:H(JSON.stringify(assembly,null,2)+"\n"),new_discovery_transition_evaluations:612,transition_recomputations_during_preparation:0,original_queries:0,Lean_launches:0,P196_status:"UNRESOLVED",adapter_template:{git_blob:"cf482fef0235467ae7de69abcd8953d94eb2b9fb",source_sha256:"e574272091eca969a4796e240eb04f7ce0b1f7a1d55ac9415d80b993440c789b",changes:"Namespace/prefix,16-edge cutoff, own step qualifications, and removal of unused indexed0 audit; actual all3-root adapter body retained."}};
store("prefix1741315_proof_files",files);store("prefix1741315_proof_assembly",assembly);store("prefix1741315_proof_manifest",manifest);store("prefix1741315_proof_manifest_text",JSON.stringify(manifest,null,2)+"\n");
text({sources:rows,kernel_checks:assembly.kernel_checks,audits:Object.keys(ep).length,manifest_sha256:H(JSON.stringify(manifest,null,2)+"\n")});
