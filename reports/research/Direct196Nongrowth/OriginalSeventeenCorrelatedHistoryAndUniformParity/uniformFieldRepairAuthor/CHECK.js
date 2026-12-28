function verify(A){
 const I=A.input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,outer};")();
 const checks=[],bindings=[],nf=s=>P.compact(P.outer(s));
 function check(name,ok){if(!ok){const e=new Error(name);e.partial={checks:checks.length,checksPassed:checks,bindings};throw e;}checks.push({name,pass:true});}
 function bind(name,a,b){check(name,nf(a)===nf(b));bindings.push({name,actual:a,expected:b});}
 function exact(name,a){const b=H.utf8(a.raw);check(name+" Git",H.gitBlob(b)===a.pin.git_blob);check(name+" bytes",b.length===a.pin.bytes);check(name+" SHA256",H.sha256(b)===a.pin.sha256);}
 for(const[k,a]of Object.entries(O))exact(k,a);for(const a of I.selected){exact(a.role+" original source",a.source);exact(a.role+" unchanged audit",a.audit);}for(const a of I.providers)exact(a.path,a);exact("K3 specification",I.spec);
 const ledger=JSON.parse(O.ledger.raw);
 for(const r of ledger.records){
  const a=I.selected.find(x=>x.role===r.role),n=O[r.role+"Source"].raw;
  let f=a.source.raw;for(const s of [...r.spans].reverse()){check(r.role+" exact before span",f.slice(s.oldOffset,s.oldOffset+s.before.length)===s.before);f=f.slice(0,s.oldOffset)+s.after+f.slice(s.oldOffset+s.before.length);}
  check(r.role+" whole forward",f===n);let v=n;for(const s of [...r.spans].reverse()){check(r.role+" exact after span",v.slice(s.newOffset,s.newOffset+s.after.length)===s.after);v=v.slice(0,s.newOffset)+s.before+v.slice(s.newOffset+s.after.length);}check(r.role+" whole inverse",v===a.source.raw);
  check(r.role+" no stale direct path",!n.includes(I.oldPath));
  const names=[...a.source.raw.matchAll(/^(?:private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  for(const name of names){const before=P.decl(a.source.raw,"theorem "+name),after=P.decl(n,"theorem "+name);bind(r.role+" whole public/private type "+name,after.header,before.header);}
  check(r.role+" audit exact immutable pin",r.auditUnchanged.git_blob===a.audit.pin.git_blob);
 }
 function provider(end){const a=I.providers.find(x=>x.path.endsWith(end));if(!a)throw Error("provider "+end);return a.raw;}
 function structure(raw,name){const a=raw.indexOf("structure "+name),b=raw.indexOf("\n\n",a);if(a<0||b<0)throw Error("structure "+name);return raw.slice(a,b);}
 const clock=structure(provider("OneNineClockFrontier.lean"),"OneNineClockProfiledRun");
 const one=structure(provider("OneNineEntryFrontier.lean"),"OneNineEntryProfiledRun");
 const strong=structure(provider("StrongEntryFrontier.lean"),"StrongEntryProfiledRun");
 const entry=structure(provider("EntryFrontier.lean"),"EntryProfiledRun");
 const full=structure(provider("FullProfiledFrontier.lean"),"FullProfiledRun");
 const profile=structure(provider("/ProfiledFrontier.lean"),"ProfiledRun");
 for(const[name,raw,field]of[
 ["clock.previous",clock,"previous : OneNineEntryProfiledRun t L k W d e g"],
 ["entry.original",one,"original : StrongEntryProfiledRun t L k W d e g"],
 ["strong.entry",strong,"entry : EntryFrontier.EntryProfiledRun t L k W d e g"],
 ["entry.full",entry,"full : FullProfiledRun t L k d e"],
 ["full.profiled",full,"profiled : ProfiledRun t L k d e"],
 ["profile.three",profile,"three : k = 3 → ThreeProfile L e"]]){check("typed field "+name,nf(raw).includes(nf(field)));bindings.push({name,field,record:raw});}
 check("clock has no declared full field",!/^\s+full\s*:/m.test(clock));
 check("held providers expose no direct clock full alias",!I.providers.some(a=>/\b(?:def|abbrev|theorem)\s+OneNineClockProfiledRun\.full\b/.test(a.raw)));
 const a=I.spec.raw.indexOf("def K3NotNine"),b=I.spec.raw.indexOf("\n\n",a),spec=I.spec.raw.slice(a,b);check("original K3 exact clock subtype",nf(spec).includes(nf("OneNineClockProfiledRun T ell 3 W D E G")));
 const fields=P.spine(P.prop(spec.slice(spec.indexOf(":=")+2)));check("K3 seven original fields",fields.length===7);bind("sixth actual record",fields[5].raw,"OneNineClockProfiledRun T ell 3 W D E G");
 check("corrected path exact",I.newPath==="hfull.previous.original.entry.full.profiled.three");
 const end="end Direct196Nongrowth.K3NotNineFifteenIncomingLower\n";
 check("corrected upper retains whole corrected guarded",O.upperSource.raw.startsWith("import P196.Direct196Nongrowth.TwoNongrowingHighExitBound\n"+O.guardedSource.raw.slice(0,-end.length)));
 check("corrected parity retains whole corrected upper",O.paritySource.raw.startsWith(O.upperSource.raw.slice(0,-end.length)));
 check("corrected even retains whole corrected parity",O.evenSource.raw.startsWith("import P196.Direct196Nongrowth.TenNinePairInterruption\n"+O.paritySource.raw.slice(0,-end.length)));
 return{schema:"uniform-guard-profile-path-repair-author-v1",status:"PASS_STATIC_PROFILE_PATH_REPAIR_SOURCE_ONLY",checks:checks.length,typedBindings:bindings.length,results:checks,bindings,ledger:O.ledger.pin,sourceConstruction:1,selectedComparison:1,sourceChanges:"Only the selected record-projection paths; public types, audits, mathematical clauses and every other proof byte unchanged.",nativeInvocations:0,oldMathematicalComparisonsReplayed:0};
}