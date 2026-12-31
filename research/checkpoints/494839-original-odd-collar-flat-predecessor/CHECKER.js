function check(ctx,H){
 const checks=[];function C(name,ok){checks.push({name,pass:!!ok});}
 const E=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const rows=[...ctx.providers,...ctx.subjects];
 C("13 complete source modules",rows.length===13);
 C("ten accepted providers and one pending Odd supplier",ctx.providers.length===11&&ctx.providers.filter(x=>x.current_guard5_binding).length===10);
 C("two own sources",ctx.subjects.length===2);
 for(const r of rows){
   C(r.module+" full raw hash",pinEq(H.textPin(r.source_text),r.source));
   C(r.module+" literal import order",E([...r.source_text.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),r.imports));
   if(r.current_guard5_binding){
     C(r.module+" original accepted source identity",pinEq(r.source,r.current_guard5_binding.source));
     C(r.module+" original accepted object identity",pinEq(r.object,r.current_guard5_binding.object));
   }
 }
 for(const s of ctx.subjects){
   C(s.module+" literal options",E([...s.source_text.matchAll(/^set_option .+$/gm)].map(x=>x[0]),s.options));
   C(s.module+" literal ordered audits",E([...s.source_text.matchAll(/^#print axioms (.+)$/gm)].map(x=>({command:x[0],name:s.module+"."+x[1]})),s.audits));
   C(s.module+" no unchecked admissions",!/\b(sorry|admit|native_decide|axiom)\b/.test(s.source_text.replace(/^#print axioms.*$/gm,"")));
   C(s.module+" no executable command",!/^#(?:eval|reduce|guard|check)\b/m.test(s.source_text));
 }
 C("seven intended public axiom reports",ctx.subjects.reduce((n,s)=>n+s.audits.length,0)===7);
 C("eight declarations including profile",ctx.own_declarations.length===8);
 for(const d of ctx.own_declarations){
   const s=ctx.subjects.find(x=>x.module===d.module);
   C(d.qualified_name+" exact full declaration",s.source_text.slice(d.start_utf16,d.start_utf16+d.full_declaration.length)===d.full_declaration);
   C(d.qualified_name+" complete header prefix",d.full_declaration.startsWith(d.full_header));
   C(d.qualified_name+" header hash",pinEq(H.textPin(d.full_header),d.header_identity));
   C(d.qualified_name+" body hash",pinEq(H.textPin(d.full_declaration),d.declaration_identity));
 }
 for(const d of ctx.contracts){
   const s=ctx.providers.find(x=>x.module===d.module);
   C(d.qualified_name+" exact supplier declaration",s.source_text.slice(d.start_utf16,d.start_utf16+d.full_declaration.length)===d.full_declaration);
   C(d.qualified_name+" exact complete header",d.full_declaration.startsWith(d.full_header));
 }
 const c=ctx.contracts.find(x=>x.name==="closed_safe_guarded_two_step_odd_collar");
 C("caller header includes both let bindings",c.full_header.includes("let r := nextColumns q L")&&c.full_header.includes("let R := nextWidth q L"));
 C("caller header includes terminal word",c.full_header.endsWith("some (2 * (r m - 10))⟩ : Word)"));
 C("DecimalDigits carry contract has exact original definition",ctx.contracts.find(x=>x.qualified_name==="DecimalDigits.carry").start_utf16===18949);
 const names=new Set(rows.map(x=>x.module));
 C("unique modules",names.size===rows.length);
 for(const e of ctx.graph.edges)C(e.from+" -> "+e.to,names.has(e.to)||e.to==="Std");
 const active=new Set(),done=new Set();let acyclic=true;
 function visit(n){if(active.has(n)){acyclic=false;return;}if(done.has(n))return;active.add(n);for(const e of ctx.graph.edges.filter(e=>e.from===n&&e.kind==="project"))visit(e.to);active.delete(n);done.add(n);}
 for(const n of names)visit(n);C("acyclic full source closure",acyclic);
 C("old source original hash",pinEq(H.textPin(ctx.old_source),ctx.old_pin));
 const inv=ctx.pure_inverse;let f=inv.complete_before;for(const o of inv.operations){C("pure inverse unique before",f.split(o.before).length===2);f=f.replace(o.before,o.after);}C("pure forward whole source",f===ctx.subjects[0].source_text);
 let b=inv.complete_after;for(const o of [...inv.operations].reverse()){C("pure inverse unique after",b.split(o.after).length===2);b=b.replace(o.after,o.before);}C("pure reverse original draft",b===ctx.old_source);
 C("Actual whole addition bytes",ctx.actual_inverse.after===ctx.subjects[1].source_text&&ctx.actual_inverse.before==="");
 const originalHeader=ctx.own_declarations.find(x=>x.name==="closed_safe_guarded_flat_predecessor").full_header;
 C("original caller parameter sequence retained",originalHeader.includes(c.full_header.slice(c.full_header.indexOf("{N : Nat}"),c.full_header.indexOf(" :\n    let r"))));
 C("only first-flat branch hypothesis appended",originalHeader.includes("(hFirst : carry q L = 0)"));
 C("literal same prior profile retained",ctx.subjects[1].source_text.includes("prior := p'"));
 for(const s of ["next_flat","predecessor_word","guarded","terminal_word","inner_cut","inner_balance","last_coefficient","last_cut","selected_center_cut"])C("actual profile "+s,ctx.subjects[1].source_text.includes(s+" :")||ctx.subjects[1].source_text.includes(s+" := "));
 return{schema:"P196_ODD_COLLAR_FLAT_PREDECESSOR_STATIC_CHECKS_V1",checks,count:checks.length,failures:checks.filter(x=>!x.pass),source_execution:0,finite_searches:0};
}