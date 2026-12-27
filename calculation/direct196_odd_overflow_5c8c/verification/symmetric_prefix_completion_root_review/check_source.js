function reviewSymmetricCompletion(source,audit,metadata,providers){
 const checks=[],c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const count=(s,t)=>s.split(t).length-1,trim=s=>s.replace(/\s+/g," ").trim();
 c("sole pending stitching import",source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.Direct196Overflow.PrefixCentreStitching");
 c("no placeholders, axioms or weakened compiler options",!/\b(?:sorry|admit|unsafe|axiom|native_decide)\b|set_option\s+(?:warningAsError|linter\.\S+)\s+false/.test(source+"\n"+audit));
 c("exact strict source options",source.includes("set_option autoImplicit false\nset_option Elab.async false"));
 for(const d of metadata.definitions.definitions)c("complete new definition "+d.name,source.includes(d.body)&&count(source,d.body)===1);
 for(const e of metadata.types.endpoints){
  c("complete public header "+e.name,source.includes(e.header)&&count(source,e.header)===1);
  c("full independent imported proposition "+e.name,audit.includes(e.header.replace("theorem "+e.name,"example")));
  c("audit calls exact endpoint "+e.name,audit.includes("exact "+e.name+" "));
  c("source/audit print same endpoint "+e.name,source.includes("#print axioms "+e.name)&&audit.includes("#print axioms Direct196Overflow.SymmetricPrefixCompletion."+e.name));
 }
 for(const h of metadata.foreign.interfaces){const p=h.module.includes("PrefixCentreStitching")?providers.stitching:providers.foundation;c("actual complete supplier header "+h.name,p.includes(h.header));}
 for(const h of metadata.reuse.copies){c("private helper exact in target",source.includes(h.body));c("private helper exact in original source",providers.centre.includes(h.body));}
 const fns=["valid_word_realizable (q 0) (W 0) hfirst.1 hfirst.2.1","representation_next (Lychrel196.orbit N j) e (q j) (W j) he hr","change Canonical (Lychrel196.step (Lychrel196.orbit N j)) f (W (j+1))","exact heq.trans (hmap j (by omega) i hi).symm"];
 for(const v of fns)c("original same-orbit realization receipt "+v,source.includes(v));
 c("all original admissibility components retained",source.includes("hfirst.2.2.1 hfirst.2.2.2.1 hfirst.2.2.2.2"));
 c("same prefix and true physical midpoint exposed",source.includes("(∀ i, i≤n → p' i=p i)")&&source.includes("Terminal (p' (completeWidth n C/2))"));
 c("finite maps restricted to complete own target width",source.includes("∀ i, i<W (j+1) →")&&source.includes("∀ i, i<W j → columnSum d (W j) i=q j i"));
 const centres=[[],[0],[18],[7,7],[2,18,2],[7,12,12,4,12,12,7]];
 const valid=C=>C.every((v,i)=>0<=v&&v<=18&&v===C[C.length-1-i]&&(i!==C.length-1-i||v%2===0));
 for(let n=0;n<=6;n++)for(const C of centres){
  const x=i=>[1,18,0,9,3,11,17][i%7],L=2*n+C.length,word=Array.from({length:n},(_,i)=>x(i)).concat(C,Array.from({length:n},(_,i)=>x(n-1-i)));
  const at=i=>i<n?x(i):i<n+C.length?(C[i-n]??0):x(Math.max(0,2*n+C.length-1-i));
  c("three index regions agree with literal concatenation n"+n+" centre"+JSON.stringify(C),word.every((v,i)=>v===at(i))&&word.length===L);
  c("same centre and reflection n"+n+" centre"+JSON.stringify(C),JSON.stringify(word.slice(n,L-n))===JSON.stringify(C)&&word.every((v,i)=>v===word[L-1-i]));
  if(n>0)c("all five admissibility fields n"+n+" centre"+JSON.stringify(C),valid(C)&&L>0&&word[0]>0&&word.every(v=>v<=18)&&word.every((v,i)=>i!==L-1-i||v%2===0));
 }
 for(const C of [[1],[19,19],[0,1,0],[1,2]])c("invalid centre is not admitted "+JSON.stringify(C),!valid(C));
 return{status:"INDEPENDENT_SOURCE_API_REVIEW_NATIVE_PENDING",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:"Source/API, original supplier headers and bounded indexing controls only; no native compilation, replay, new accepted theorem or all-k pump instantiation."};
}
