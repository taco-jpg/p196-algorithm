function incomingIBindings(source, docs, copies, audit, auditPin, imports, accepted, H) {
 const checks=[];const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("source",eq(H(source.complete_source),source.source),"Whole source identity.");
 ck("imports",eq([...source.complete_source.matchAll(/^import (.*)$/gm)].map(m=>m[1]),imports),"Exact direct imports.");
 ck("declarations",source.declarations.length===5,"Five complete declarations.");
 ck("public-endpoint",source.declarations.filter(d=>d.kind==="theorem"&&!d.private).length===1,"One public theorem endpoint.");
 for(const [i,d]of source.declarations.entries()){
  ck("decl-"+i,source.complete_source.includes(d.complete_text)&&eq(H(d.complete_text),d.complete_pin),"Complete declaration.");
  ck("header-"+i,d.complete_text.startsWith(d.header)&&eq(H(d.header),d.header_pin),"Exact declaration header.");
 }
 for(const [i,d]of docs.entries()){
  ck("doc-"+i,eq(H(d.complete_source),d.source),"Whole defining source.");
  for(const [j,a]of d.selected_interfaces.entries()){
   const text=a.complete_text||a.complete_declaration,pin=a.complete_pin||a.complete_declaration_pin;
   ck("api-"+i+"-"+j,d.complete_source.includes(text)&&eq(H(text),pin),"Exact complete selected interface.");
   ck("api-header-"+i+"-"+j,text.startsWith(a.header)&&eq(H(a.header),a.header_pin),"Exact selected header.");
  }
 }
 ck("copies",copies.length===2&&copies.every(c=>c.exact_whole_declaration&&eq(c.current,c.donor)&&c.independent_credit===0),"Two accepted925d utilities copied exactly.");
 ck("audit",eq(H(audit),auditPin),"Complete literal imported audit.");
 const d=source.declarations.find(d=>!d.private&&d.kind==="theorem"),norm=audit.replace(/\b_(hL|hi|hp)\b/g,"$1");
 ck("literal-type",norm.includes("example : "+d.full_type+" :="),"Whole theorem type, proof-binder alpha-renaming only.");
 ck("audit-flags",["set_option Elab.async false","set_option pp.deepTerms true","set_option pp.maxSteps 1000000"].every(x=>audit.includes(x)),"Synchronous complete type printing.");
 ck("audit-order",audit.includes("#check "+d.full_name+"\n#print axioms "+d.full_name),"Full type/axiom output endpoints.");
 const rec=source.declarations.find(d=>d.kind==="def").complete_text;
 ck("same-actual-target",rec.includes("Canonical (orbit 196 t) i L ∧ 7≤L ∧")&&rec.includes("wordPrefix (columnSum i L) 6=[1,3,6,8,13,17] ∧ 0<t ∧"),"Original actual target/width/prefix are retained.");
 ck("same-previous-actual",rec.includes("Canonical (orbit 196 (t-1)) z K ∧ 6≤K ∧ t-1<t ∧ K+1=L ∧"),"Genuine earlier canonical witness, strict time and width decrease.");
 ck("full-map",rec.includes("(∀ j, j<L → nextColumns (columnSum z K) K j=columnSum i L j)"),"Full map is retained.");
 ck("source-nine",rec.includes("(d=0 → c=0 ∧ e=0)"),"Explicit source-nine port condition.");
 ck("accepted-closure",accepted.length===106&&imports.every(m=>accepted.some(r=>r.module===m&&r.object)),"All direct imports and complete selected closure are accepted provider rows.");
 return {total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}