function reviewNative48TwoRepairCore(I,H){
 const checks=[],findings=[];let topic="Whole immutable source custody";
 const ck=(name,ok)=>{checks.push({topic,name,pass:!!ok});if(!ok)findings.push({topic,name});};
 const eq=(name,a,b)=>ck(name,H.equal(a,b));const js=k=>JSON.parse(I.docs[k].raw);
 for(const [k,w]of Object.entries(I.docs)){eq(k+" whole identity",H.textPin(w.raw),w.pin);eq(k+" complete readback",w.readback,true);}
 const p=js("primary"),v=js("inverse"),inventory=js("inventory"),result=js("original_result");
 eq("two exact repairs",p.repairs.length,2);eq("two whole inverse entries",v.repairs.length,2);eq("original result inventory",result.inventory,I.docs.inventory.pin);
 eq("original actual run",result.run_id,53345309804);eq("original actual head",result.head,"0074f5fa6485cb5e10949d4ebc99cf8e037af089");eq("original evidence status",result.status,"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE");
 const expectedModules=["P196.OriginalMotifReturnedScalarGrowthCalendar","P196.OriginalMotifScalarFourColumn"];
 const expectedSource=[{offset_utf16:791,before:"open DecimalQuantitativeMass\n",after:"open DecimalQuantitativeMass\nopen P196.OriginalArithmeticGuard (V)\n"},{offset_utf16:1037,before:"  change (a+2*b+4*c+8*d)%2=a ∧\n    ((a+2*b+4*c+8*d)/2)%2=b ∧\n    ((a+2*b+4*c+8*d)/4)%2=c ∧\n    ((a+2*b+4*c+8*d)/8)%2=d\n",after:"  simp only [bit, pack, Nat.pow_zero, Nat.pow_succ, Nat.mul_one, Nat.div_one]\n"}];
 for(let i=0;i<2;i++){
  const r=p.repairs[i],z=v.repairs[i],prefix="r"+i+"_",prior=js(prefix+"prior_API"),peer=js(prefix+"prior_peer");
  topic="Exact bidirectional source and driver inverses";
  eq("module "+i,r.module,expectedModules[i]);eq("inverse module "+i,z.module,r.module);eq("exact source region "+i,z.source.regions,[expectedSource[i]]);
  for(const kind of ["source","driver"]){
   const before=I.docs[prefix+"prior_"+kind],after=I.docs[prefix+kind],q=z[kind];
   eq(i+" "+kind+" old pin",q.before,before.pin);eq(i+" "+kind+" new pin",q.after,after.pin);
   eq(i+" "+kind+" old whole inverse",q.before_utf8,before.raw);eq(i+" "+kind+" new whole inverse",q.after_utf8,after.raw);
   eq(i+" "+kind+" primary prior",r["prior_"+kind],before.pin);eq(i+" "+kind+" primary current",r[kind],after.pin);
   let out=before.raw;
   for(const t of [...q.regions].sort((a,b)=>b.offset_utf16-a.offset_utf16)){eq(i+" "+kind+" exact old region "+t.offset_utf16,out.slice(t.offset_utf16,t.offset_utf16+t.before.length),t.before);out=out.slice(0,t.offset_utf16)+t.after+out.slice(t.offset_utf16+t.before.length);}
   eq(i+" "+kind+" whole forward",out,after.raw);
   let back=after.raw,shift=0;const adapted=q.regions.map(t=>{const a={...t,newOffset:t.offset_utf16+shift};shift+=t.after.length-t.before.length;return a;});
   for(const t of adapted.reverse()){eq(i+" "+kind+" exact new region "+t.newOffset,back.slice(t.newOffset,t.newOffset+t.after.length),t.after);back=back.slice(0,t.newOffset)+t.before+back.slice(t.newOffset+t.after.length);}
   eq(i+" "+kind+" whole reverse",back,before.raw);
  }
  eq("driver region count "+i,z.driver.regions.length,i===0?1:0);
  if(i===0)eq("driver exact matching namespace opening",z.driver.regions[0],{...expectedSource[0],offset_utf16:55});
  topic="Literal declarations and complete public types";
  const oldRows=H.contractDeclarations(I.docs[prefix+"prior_source"].raw),rows=H.contractDeclarations(I.docs[prefix+"source"].raw);
  eq("declaration count "+i,rows.length,i===0?1:16);eq("declaration order "+i,rows.map(x=>x.name),oldRows.map(x=>x.name));
  for(let n=0;n<rows.length;n++){const a=oldRows[n],b=rows[n];eq(i+" complete header "+b.name,b.full_header,a.full_header);eq(i+" visibility "+b.name,b.private,a.private);if(!(i===1&&b.name==="pack_bits"))eq(i+" whole unaffected declaration "+b.name,b.full_declaration,a.full_declaration);}
  eq("public type count "+i,prior.public_types.length,i===0?1:3);eq("primary full type count "+i,r.public_types,prior.public_types.length);
  for(const t of prior.public_types){
   const header=t.complete_source_header||t.complete_source_type;
   ck(i+" complete source type retained "+t.name,I.docs[prefix+"prior_source"].raw.includes(header)&&I.docs[prefix+"source"].raw.includes(header));
   ck(i+" full bound driver example retained "+t.name,I.docs[prefix+"prior_driver"].raw.includes(t.complete_imported_example)&&I.docs[prefix+"driver"].raw.includes(t.complete_imported_example));
  }
  const audits=s=>(s.match(/^#print axioms .+$/gm)||[]);
  eq("source audit commands literal "+i,audits(I.docs[prefix+"source"].raw),audits(I.docs[prefix+"prior_source"].raw));eq("driver audit commands literal "+i,audits(I.docs[prefix+"driver"].raw),audits(I.docs[prefix+"prior_driver"].raw));eq("audit count "+i,audits(I.docs[prefix+"source"].raw).length,1);eq("primary ordered audit count "+i,r.ordered_audits,1);
  if(i===0)eq("complete six-let header",prior.public_types[0].complete_source_header.match(/\blet\s/g).length,6);
  topic="Measured diagnostic and consumed-source separation";
  const d=I.docs[prefix+"original_diagnostic"],receipt=js(prefix+"receipt"),consumed=js(prefix+"consumption"),index=i===0?1:6;
  eq("exact inverse diagnostic "+i,z.diagnostic,d.pin);eq("whole diagnostic inverse "+i,z.diagnostic_utf8,d.raw);eq("primary original diagnostic "+i,r.original_diagnostic,d.pin);
  eq("receipt exact rejected original "+i,receipt.source,I.docs[prefix+"prior_source"].pin);eq("receipt rejection "+i,receipt.status,"REJECTED");eq("receipt exit one "+i,receipt.exit_code,1);eq("receipt one original invocation "+i,receipt.original_invocations,1);eq("receipt source compiler one "+i,receipt.new_guard_source_compiler_invocations,1);eq("receipt no adoptable object "+i,receipt.adoptable_object,false);
  eq("whole stdout bytes "+i,receipt.stdout,{bytes:d.pin.bytes,sha256:d.pin.sha256});eq("consumed exact source "+i,consumed.target.source,I.docs[prefix+"prior_source"].pin);eq("consumed exact driver "+i,consumed.target.public_type_audit.source,I.docs[prefix+"prior_driver"].pin);eq("consumed old API "+i,consumed.target.api,I.docs[prefix+"prior_API"].pin);eq("consumed old peer "+i,consumed.target.peer,I.docs[prefix+"prior_peer"].pin);eq("consumed no reentry "+i,consumed.reentry_allowed,false);
  for(const [path,doc]of [["STDOUT.txt",d],["RECEIPT.json",I.docs[prefix+"receipt"]],["SOURCE_CONSUMED.json",I.docs[prefix+"consumption"]]])eq("inventory exact "+index+"/"+path,inventory.files.find(x=>x.path==="source_"+index+"/"+path)?.pin,doc.pin);
  eq("no imported-type entry after rejected source "+i,inventory.files.some(x=>x.path.startsWith("source_"+index+"_public_types/")),false);
  ck("fresh source identity "+i,I.docs[prefix+"source"].pin.git_blob!==I.docs[prefix+"prior_source"].pin.git_blob);
  ck("exact measured error content "+i,i===0?d.raw.includes(":38:22: error: unknown identifier 'V'"):d.raw.includes(":36:2: error: 'change' tactic failed"));
  topic="Prior complete peers and truthful current API boundary";
  for(const kind of ["source","driver"])eq("retained full peer "+i+" "+kind,peer.subject[kind],I.docs[prefix+"prior_"+kind].pin);
  eq("retained full peer "+i+" API",peer.subject.API,I.docs[prefix+"prior_API"].pin);eq("retained prior peer findings "+i,peer.findings,[]);eq("current API explicitly pending "+i,r.source_API,null);eq("current peer explicitly pending in original work "+i,r.source_peer,null);
  ck("current source contains no prohibited proof placeholder "+i,!/\b(sorry|admit|axiom|native_decide)\b/.test(H.maskLean(I.docs[prefix+"source"].raw)));
 }
 topic="Qualified V owner and exact namespace correction";
 const a0=js("r0_prior_API"),vc=a0.used_defining_contracts.contracts.find(x=>x.qualified_name==="P196.OriginalArithmeticGuard.V"),provider=js("providers233").providers.find(x=>x.module==="P196.OriginalArithmeticGuard.Numeric");
 eq("V exact complete definition",vc.full_declaration,"def V (w : Word) : Nat := value (columns w) (width w)");eq("V complete owner pin",vc.source,I.docs.V_owner.pin);eq("V actual233 provider owner",provider.source,I.docs.V_owner.pin);eq("V namespace",vc.namespace,"P196.OriginalArithmeticGuard");eq("V exact owner slice",I.docs.V_owner.raw.slice(vc.source_start_utf16,vc.source_end_utf16),vc.full_declaration);eq("V header identity",H.textPin(vc.full_header),vc.header_identity);eq("V declaration identity",H.textPin(vc.full_declaration),vc.declaration_identity);
 ck("V object remains qualified",provider.object.bytes>0&&provider.qualification.git_blob.length===40);
 eq("Growth whole theorem literal",H.contractDeclarations(I.docs.r0_source.raw)[0].full_declaration,H.contractDeclarations(I.docs.r0_prior_source.raw)[0].full_declaration);
 topic="FourColumn explicit arithmetic normalization";
 const sdk=js("sdk");for(const qn of ["Nat.pow_zero","Nat.pow_succ","Nat.mul_one","Nat.div_one"]){
  const c=sdk.contracts.find(x=>x.qualified_name===qn);ck("full SDK contract exists "+qn,!!c);if(!c)continue;
  const w=I.docs["sdk_"+c.source.git_blob];eq("SDK whole owner "+qn,w.pin,c.source);eq("SDK exact full declaration "+qn,w.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);eq("SDK full header identity "+qn,H.textPin(c.full_header),c.header_identity);eq("SDK full declaration identity "+qn,H.textPin(c.full_declaration),c.declaration_identity);eq("SDK start byte "+qn,H.utf8(w.raw.slice(0,c.source_start_utf16)).length,c.source_start_byte);eq("SDK end byte "+qn,H.utf8(w.raw.slice(0,c.source_end_utf16)).length,c.source_end_byte);
 }
 const old=H.contractDeclarations(I.docs.r1_prior_source.raw).find(x=>x.name==="pack_bits"),now=H.contractDeclarations(I.docs.r1_source.raw).find(x=>x.name==="pack_bits");
 eq("pack_bits whole exact fragment replacement",now.full_declaration,old.full_declaration.replace(expectedSource[1].before,expectedSource[1].after));ck("unchanged omega follows explicit normalization",now.full_declaration.includes(expectedSource[1].after+"  omega"));
 eq("FourColumn whole driver literal",I.docs.r1_driver.raw,I.docs.r1_prior_driver.raw);
 topic="Complete author delivery and no execution";
 eq("complete author placements",I.delivery.length,17);for(const r of I.delivery){eq("delivery pin "+r.path,r.document.pin,r.pin);eq("delivery whole hash "+r.path,H.textPin(r.document.raw),r.pin);eq("delivery full readback "+r.path,r.document.readback,true);}
 for(const[k,x]of Object.entries(p.execution))eq("author recorded zero "+k,x,0);
 return{schema:"P196_FRONTIER_NATIVE48_TWO_REPAIR_CORE_CHECKS_V1",comparisons:checks.length,topics:[...new Set(checks.map(x=>x.topic))],checks,findings,execution:{compiler:0,native:0,graph_search:0,certificate_evaluation:0,original_endpoint:0,refs:0},scope:"Distinct narrow measured source/type repair review atop retained complete peers; fresh full APIs and compilation remain pending."};
}
