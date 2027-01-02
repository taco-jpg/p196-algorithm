function checkReturnedBoundary47Repair(I,H){
const checks=[],findings=[];const c=(topic,name,b)=>{checks.push({topic,name,pass:!!b});if(!b)findings.push({topic,name});},e=(t,n,a,b)=>c(t,n,H.equal(a,b)),D=I.documents;
for(const[k,w]of Object.entries(D))e("whole identities","complete pin "+k,H.textPin(w.raw),w.pin);
const old=D.prior_source.raw,cur=D.source.raw,driver=D.driver.raw,iv=JSON.parse(D.inverse.raw),work=JSON.parse(D.work.raw),prior=JSON.parse(D.prior_peer.raw);
e("whole inverse","before pin",iv.old_source,D.prior_source.pin);e("whole inverse","after pin",iv.new_source,D.source.pin);e("whole inverse","driver pin",iv.unchanged_driver,D.driver.pin);
e("whole inverse","complete before snapshot",iv.before_utf8,old);e("whole inverse","complete after snapshot",iv.after_utf8,cur);e("whole inverse","complete unchanged driver snapshot",iv.driver_utf8,driver);e("whole inverse","one region",iv.edits.length,1);
const r=iv.edits[0],at=r.old_start_utf16;
e("whole inverse","exact original region",old.slice(at,at+r.old_text.length),r.old_text);
e("whole inverse","exact current region",cur.slice(at,at+r.new_text.length),r.new_text);
e("whole inverse","forward reconstruction",old.slice(0,at)+r.new_text+old.slice(at+r.old_text.length),cur);
e("whole inverse","reverse reconstruction",cur.slice(0,at)+r.old_text+cur.slice(at+r.new_text.length),old);
const a=H.contractDeclarations(old),b=H.contractDeclarations(cur),hdr=d=>d.full_declaration.slice(0,d.full_declaration.indexOf(" := by")).trimEnd();
e("declaration preservation","ten declaration names",a.map(x=>x.name),b.map(x=>x.name));e("declaration preservation","declaration count",b.length,10);
for(let i=0;i<a.length;i++){e("declaration preservation","complete header "+a[i].name,hdr(a[i]),hdr(b[i]));if(a[i].name!=="returned_scalar_core_legal_calendar_with_growth")e("declaration preservation","whole unchanged declaration "+a[i].name,a[i].full_declaration,b[i].full_declaration);}
e("declaration preservation","sole changed declaration",a.filter((x,i)=>x.full_declaration!==b[i].full_declaration).map(x=>x.name),["returned_scalar_core_legal_calendar_with_growth"]);
const pubs=b.filter(x=>!x.private),ex=[...driver.matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*(P196\.[A-Za-z0-9_.]+)/g)].map(m=>({type:m[1],target:m[2]})),norm=s=>s.replace(/\s+/g," ").trim();
e("full public types","two complete public examples",ex.length,2);e("full public types","two public declarations",pubs.length,2);
for(let i=0;i<2;i++){e("full public types","complete five-let source header "+i,hdr(pubs[i]),iv.full_public_headers[i].header);e("full public types","actual driver target "+i,ex[i].target,"P196.OriginalMotifReturnedScalarBoundary."+pubs[i].name);e("full public types","complete type projection "+i,norm(ex[i].type),norm(H.typeFromHeader(hdr(pubs[i]))));e("full public types","five nested lets retained "+i,(ex[i].type.match(/\blet\s/g)||[]).length,5);}
const audit=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);e("full public types","source and driver audit order",audit(cur),audit(driver));e("full public types","old and new audit order",audit(old),audit(cur));
e("measured scope","diagnostic exact pin",work.measured_diagnostic,D.stdout.pin);
c("measured scope","original first dependent-if mismatch",D.stdout.raw.includes(":200:6: error: type mismatch")&&D.stdout.raw.includes("hve (j + 1) hn"));
c("measured scope","original seam projection mismatch",D.stdout.raw.includes(":206:8: error: type mismatch")&&D.stdout.raw.includes("edge_source_transport_overflow"));
c("measured scope","original modulo index mismatch",D.stdout.raw.includes(":208:6: error: type mismatch")&&D.stdout.raw.includes("Eq.trans he (hve 0 hp)"));
e("measured scope","prior source on retained complete peer",prior.subject.source,D.prior_source.pin);
e("measured scope","prior driver on retained complete peer",prior.subject.driver,D.driver.pin);
e("measured scope","new work source",work.full_source_utf8,cur);e("measured scope","new work driver",work.full_driver_utf8,driver);
c("dependent proof boundary","explicit interior branch",r.new_text.includes("⟨scalarCore (f ((j+1)+1)), ve (j+1) hn⟩ := dif_pos hn"));
c("dependent proof boundary","explicit seam branch",r.new_text.includes("⟨scalarCore (f 1), edge_source_transport (ve 0 hp) hs⟩ := dif_neg hn"));
c("dependent proof boundary","two projections of full dependent state",r.new_text.split("fun z : Σ b : Frame, MotifEdge (scalarCore (f (j+1))) b =>").length===3);
c("dependent proof boundary","local dependent index eliminator",r.new_text.includes("(hii : i = i') : (e i hi).overflow = (e i' hi').overflow := by\n      cases hii\n      rfl"));
c("dependent proof boundary","interior original index correction",r.new_text.includes("(overflow_index ((j+1)%p) (j+1) (Nat.mod_lt (j+1) hp) hn hmod).symm"));
c("dependent proof boundary","seam original index correction",r.new_text.includes("(overflow_index ((j+1)%p) 0 (Nat.mod_lt (j+1) hp) hp hmod).symm"));
c("dependent proof boundary","full return seam retained",r.new_text.includes("have hs : scalarCore (f 0) = scalarCore (f (j+1)) := by\n        rw [heq, hreturn]"));
e("dependent proof boundary","current source has no proof bypass",[...H.maskLean(cur).matchAll(/\b(?:sorry|admit|axiom|native_decide)\b/g)].map(x=>x[0]),[]);
return{schema:"P196_FRONTIER_RETURNED_BOUNDARY47_REPAIR_CORE_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,topics:[...new Set(checks.map(x=>x.topic))],findings,checks,execution:{pure_static_checks:1,Lean_invocations:0,native_invocations:0,original_endpoint_requests:0},qualification:"Bounded measured source/type repair review only; full current API and actual Lean qualification remain separate."};
}
