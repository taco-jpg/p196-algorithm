function validateDepthCompilerRepair(oldSource,newSource,repair,receipt,compilerLog,extSource,preludeSource,hash,bytes){
 const checks=[];const need=(ok,name)=>{checks.push({check:name,pass:!!ok});if(!ok)throw new Error(name)};
 need(hash(oldSource)===repair.original_source_sha256,"original exact 16330-byte source");
 need(bytes(oldSource).length===16330,"original source length");
 need(hash(newSource)===repair.source_sha256&&bytes(newSource).length===16421,"repaired source identity");
 need(repair.changes.length===2,"exactly two private proof edits");
 let raw=oldSource;for(const edit of repair.changes){
  need(hash(raw)===edit.before_sha256,"edit input "+edit.name);
  need(raw.split(edit.before).length-1===1&&edit.occurrences===1,"single exact site "+edit.name);
  raw=raw.replace(edit.before,edit.after);
  need(hash(raw)===edit.after_sha256,"edit output "+edit.name);
 }
 need(raw===newSource,"forward bytes equal frozen repair");
 for(const edit of [...repair.changes].reverse()){
  need(raw.split(edit.after).length-1===1,"unique inverse "+edit.name);
  raw=raw.replace(edit.after,edit.before);
 }
 need(raw===oldSource,"whole-source inverse equals original");
 const imports=s=>s.split("\n").filter(l=>l.startsWith("import "));
 need(JSON.stringify(imports(newSource))===JSON.stringify(imports(oldSource)),"all direct imports unchanged");
 need(imports(newSource).join("\n")==="import Lean\nimport P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness","same exact accepted direct dependency");
 const block=(s,n)=>{const start=s.indexOf("\ntheorem "+n+" ");need(start>=0,"endpoint present "+n);const rest=s.slice(start+1);const next=rest.slice(1).search(/\n(?:(?:private|noncomputable) )?(?:theorem|def|abbrev|structure|inductive|elab) /);return next<0?rest:rest.slice(0,next+1);};
 const endpoints=[];for(const name of repair.endpoints){const a=block(oldSource,name),b=block(newSource,name);need(a===b,"public declaration and body unchanged "+name);endpoints.push({name,source_sha256:hash(b),bytes:bytes(b).length});}
 need(repair.endpoints.length===8&&newSource.match(/^#print axioms /gm).length===8,"eight public endpoint audit commands retained");
 need(!/\b(?:sorry|admit|axiom|native_decide)\b/.test(newSource.replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"")),"no unsupported source proof placeholders or axioms");
 need(newSource.includes("induction n using Nat.strongRecOn with\n    | ind n ih =>"),"accepted core strong recursor retained");
 need(extSource.includes("attribute [ext] Prod PProd Sigma PSigma"),"Lean419 Init.Ext registers Prod extensionality");
 need(extSource.includes("When `@[ext]` is applied to a structure, it generates an `.ext` theorem"),"pinned ext attribute generation contract");
 need(preludeSource.includes("structure Prod (α : Type u) (β : Type v) where")&&preludeSource.includes("  fst : α\n  /-- The second element of a pair. -/\n  snd : β"),"two-field nondependent product API");
 need(receipt.module===repair.module&&receipt.source_sha256===repair.original_source_sha256,"actual failed target/source");
 need(receipt.status==="COMPILER_ERROR"&&receipt.returncode===1,"actual failure not acceptance");
 need(receipt.compiler_log_sha256===hash(compilerLog),"actual compiler log bound");
 need(receipt.protected_inputs_unchanged===true&&JSON.stringify(receipt.protected_inputs_before)===JSON.stringify(receipt.protected_inputs_after),"all original protection entries unchanged");
 need(Object.keys(receipt.protected_inputs_before).length===820,"actual 820 protection entries");
 need(!("object_sha256" in receipt)&&!("object_bytes" in receipt),"no accepted original object");
 need(compilerLog.includes(":49:2: error: unsolved goals")&&compilerLog.includes("hi : (i, a, b).fst = profileRep 0")&&compilerLog.includes("ha : (i, a, b).snd.fst = M.start")&&compilerLog.includes("hb : (i, a, b).snd.snd = M.start"),"first exact tuple error matches private repair");
 need(compilerLog.includes(":180:9: error: unknown tactic")&&compilerLog.includes("shorter : ¬∃ m, m < n ∧ HasLength M c m")&&compilerLog.includes("⊢ n ≤ m"),"second exact tactic/goal error matches private repair");
 return {schema:"p196-depth-compiler-error-repair-source-checks-v1",status:"PASS_METADATA_SOURCE_API_CHECKS",checks,endpoints,total_checks:checks.length,compiler_calls:0,checker_calls:0,proof_calls:0,controls:0,AST_calls:0};
}
