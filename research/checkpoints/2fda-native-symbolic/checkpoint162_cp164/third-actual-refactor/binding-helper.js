(input,H) => {
 const checks=[];
 const check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw new Error(id);};
 const identity=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("old-source-exact",identity(H(input.old_source),input.old_pin));
 check("current-source-exact",identity(H(input.source.complete_source),input.source.source));
 let forward=input.old_source;
 for(const h of [...input.delta.hunks].reverse()){
  check("old-hunk:"+h.id,forward.slice(h.oldStart,h.oldEnd)===h.old_text);
  forward=forward.slice(0,h.oldStart)+h.new_text+forward.slice(h.oldEnd);
 }
 check("full-forward-exact",forward===input.source.complete_source);
 let reverse=input.source.complete_source;
 for(const h of [...input.delta.hunks].reverse()){
  check("new-hunk:"+h.id,reverse.slice(h.newStart,h.newEnd)===h.new_text);
  reverse=reverse.slice(0,h.newStart)+h.old_text+reverse.slice(h.newEnd);
 }
 check("full-reverse-exact",reverse===input.old_source);
 for(const d of input.old_declarations){
  const current=input.source.declarations.find(n=>n.name===d.name);
  check("original-header:"+d.name,current.header===d.header);
 }
 for(const name of ["six_prefix_fields","nongrowing_of_small_head","seventh_scalar_bound"]){
  check("unchanged-whole:"+name,input.source.declarations.find(d=>d.name===name).complete_text===input.old_declarations.find(d=>d.name===name).complete_text);
 }
 for(const d of input.source.declarations){
  check("declaration-text:"+d.name,input.source.complete_source.includes(d.complete_text));
  check("declaration-pin:"+d.name,identity(H(d.complete_text),d.complete_pin));
 }
 for(const doc of input.docs){
  check("defining-document:"+doc.module,identity(H(doc.complete_source),doc.source));
  check("accepted-source:"+doc.module,identity(doc.source,doc.current_accepted_binding.source));
 }
 const lines=(s,p)=>s.split("\n").filter(l=>l.startsWith(p)).join("\n");
 check("imports-exact",lines(input.old_source,"import ")===lines(input.source.complete_source,"import "));
 check("options-exact",lines(input.old_source,"set_option ")===lines(input.source.complete_source,"set_option "));
 check("print-exact",lines(input.old_source,"#print axioms ")===lines(input.source.complete_source,"#print axioms "));
 check("literal-audit-exact",identity(H(input.source.audit.complete_text),input.source.audit.pin));
 check("one-public-export",input.source.ordered_public_endpoints.length===1);
 check("no-closed-inverse-rewrite",!input.source.complete_source.includes("rw [hAbranches]")&&!input.source.complete_source.includes("rw [hDbranches]")&&!input.source.complete_source.includes("rw [hFbranches]"));
 check("no-old-target-rewrite",!input.source.complete_source.includes("rw [hcols,hp] at hmem"));
 check("no-new-kernel-decisions",!input.source.complete_source.includes("decide +kernel"));
 for(const name of ["hAmem","hDmem","hFmem"])check("clear-inverse-membership:"+name,input.source.complete_source.includes("clear "+name+"\n"));
 check("six-genuine-stage-markers",input.source.complete_source.split("\n").filter(l=>l.startsWith("#check ")).length===6);
 check("all-five-accepted-support-references",["case_three_first_zero_predecessors","case_three_first_one_predecessors","case_three_second_predecessors","case_three_third_predecessors","case_three_seventh_scalar_bound"].every(n=>input.source.complete_source.includes("Actual196C2BOneJZeroCaseThreeLocalSupport."+n)));
 return {schema:"p196.orbit-route.third097-current-binding-checks.v1",status:"PASS",count:checks.length,checks,scope:"Exact current source/delta/API identity only. No Lean, finite predecessor evaluation, old author census, native, or inherited proof repetition."};
}