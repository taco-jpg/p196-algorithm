function checkGuard35CastBodies(input,read,identity){
 const checks=[],norm=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]))):v,same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,ck=(id,ok)=>checks.push({id,ok:!!ok}),doc=p=>JSON.parse(read(p.git_blob));
 let sourceDelta=0,decls=0,publicTypes=0,audits=0,unchangedDecls=0;
 for(const row of input.subjects){
  const a=doc(row.prior_API),d=doc(row.inverse),before=read(row.prior_source.git_blob),after=read(row.source.git_blob),driver=read(row.driver.git_blob),p=row.name+".";
  ck(p+"source_identity",same(identity(after),pin(row.source)));
  ck(p+"before_identity",same(identity(before),pin(row.prior_source))&&same(d.before,pin(row.prior_source)));
  ck(p+"inverse.after",same(d.after,pin(row.source)));
  ck(p+"inverse.whole_texts",d.before_utf8===before&&d.after_utf8===after);
  ck(p+"inverse.one_region",d.regions.length===1);
  const r=d.regions[0],delta=r.after.length-r.before.length;
  ck(p+"exact_region",before.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before&&before.split(r.before).length===2);
  ck(p+"whole_forward",before.slice(0,r.start_utf16)+r.after+before.slice(r.start_utf16+r.before.length)===after);
  ck(p+"whole_reverse",after.slice(0,r.start_utf16)+r.before+after.slice(r.start_utf16+r.after.length)===before);
  ck(p+"declared_body",r.declaration===row.changed_declaration);
  ck(p+"driver_unchanged",same(d.driver,pin(row.driver))&&same(a.subject.driver,pin(row.driver))&&same(identity(driver),pin(row.driver))&&a.complete_public_type_driver.whole_utf8===driver);
  ck(p+"historical_whole_source",a.whole_source_utf8===before&&same(a.subject.source,pin(row.prior_source)));
  const imports=s=>s.split("\n").filter(x=>/^import /.test(x));ck(p+"imports_unchanged",same(imports(before),imports(after)));
  ck(p+"options_opens_unchanged",same(before.split("\n").filter(x=>/^(open |set_option |namespace |noncomputable section)/.test(x)),after.split("\n").filter(x=>/^(open |set_option |namespace |noncomputable section)/.test(x))));
  ck(p+"audits_literal",same(before.split("\n").filter(x=>x.trimStart().startsWith("#print axioms ")),after.split("\n").filter(x=>x.trimStart().startsWith("#print axioms "))));
  for(const decl of a.own_declarations){
   const id=p+"declaration."+decl.name+".",start=decl.source_start_utf16,end=decl.source_end_utf16,newStart=start+(r.start_utf16<start?delta:0),newEnd=end+(r.start_utf16<end?delta:0),isChanged=decl.name===row.changed_declaration;
   ck(id+"prior_slice",before.slice(start,end)===decl.full_declaration);
   ck(id+"header_literal",before.slice(start,start+decl.full_header.length)===decl.full_header&&after.slice(newStart,newStart+decl.full_header.length)===decl.full_header);
   const expected=isChanged?decl.full_declaration.replace(r.before,r.after):decl.full_declaration;
   ck(id+"complete_body_projection",after.slice(newStart,newEnd)===expected);
   ck(id+"exact_change_scope",isChanged?(r.start_utf16>=start+decl.full_header.length&&r.start_utf16+r.before.length<=end):!decl.full_declaration.includes(r.before));
   decls++;if(!isChanged)unchangedDecls++;
  }
  for(const t of a.public_types){
   const name=t.name??t.declaration_name,header=t.full_header??t.complete_source_header,oldStart=t.source_start_utf16??t.source_declaration_start_utf16,newStart=oldStart+(r.start_utf16<oldStart?delta:0);
   ck(p+"public."+name+".header",after.slice(newStart,newStart+header.length)===header);
   const exStart=t.driver_start_utf16??t.driver_example_start_utf16,exEnd=t.driver_end_utf16??t.driver_example_end_utf16;
   ck(p+"public."+name+".whole_imported_example",driver.slice(exStart,exEnd).startsWith("example")&&driver.slice(exStart,exEnd).includes(t.qualified_name)||driver.slice(exStart,exEnd).startsWith("example")&&driver.slice(exStart,exEnd).includes(name));
   publicTypes++;
  }
  audits+=a.ordered_audits.length;sourceDelta+=row.source.bytes-row.prior_source.bytes;
  if(row.name!=="stratum")ck(p+"exact_transport",r.after===r.before.replace("omega","exact Int.ofNat_le.mpr hLowerNat")&&r.before.split("omega").length===2);
  else ck(p+"exact_coercion_normalization",r.after===r.before.replace("      have hMul",'      change (3 : Int)+((a+2 : Nat) : Int)*cycleStockShift c p j.val≤(a : Int) at hLower\n      have hMul'));
 }
 ck("counts.exact",decls===25&&unchangedDecls===22&&publicTypes===12&&audits===9&&sourceDelta===145);
 const std=read(input.Int_ofNat_le_owner.git_blob);
 ck("standard.Int_ofNat_le_complete_statement",std.includes("@[simp, norm_cast] theorem ofNat_le {m n : Nat} : (↑m : Int) ≤ ↑n ↔ m ≤ n :="));
 return{schema:"P196_GUARD35_THREE_PREVENTIVE_CAST_BODY_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),counts:{declarations:decls,other_declarations_unchanged:unchangedDecls,complete_public_types:publicTypes,ordered_audits:audits,source_byte_delta:sourceDelta},execution:{Lean:0,source:0,driver:0,native:0,endpoint:0,ref:0},qualification:"Preventive local cast changes to never-entered source identities; no native failure attributed to these subjects."};
}
