function validate(I,H,extract) {
 const results=[]; const ck=(name,ok)=>results.push({name,pass:!!ok}); const J=x=>JSON.stringify(x);
 const f=I.files,src=f["RootEightPhaseFortyThreeTwoTrailingSources.lean"],ins=H.inspectLeanSource(src);
 const dep=JSON.parse(f["dependency_bindings.json"]),core=JSON.parse(f["authority/core607.json"]),by=new Map(core.pairs.map(x=>[x.module,x]));
 ck("fixed source SHA",H.sha256(src)==="1b584bb525b8ef7834edbeecf9c99ff9121785eaa3e6d51866e80cc7b47e0bb4");
 ck("fixed source Git",H.gitBlobOfText(src,H.utf8)==="80cb501feee094b523ca6af0844e47c9cf83efa4");
 ck("fixed source bytes",H.utf8(src).length===5559);
 ck("three bodies",Object.keys(ins.declarations).length===3);
 ck("three public audits",ins.audits.length===3);
 ck("two exact imports",J(ins.imports)===J(dep.direct_imports)&&ins.imports.length===2);
 ck("unchanged resource guards",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>src.includes(x)));
 ck("no trust escape",!/\bsorry\b|\badmit\b|\bunsafe\b|^axiom\s/m.test(src));
 ck("no new private macro",!src.includes("Lean.mkPrivateNameCore")&&!/^macro /m.test(src));
 ck("exact607 authority",core.pairs.length===607&&H.sha256(f["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 for(const r of I.input_rows){const t=f[r.path];ck("input SHA "+r.path,typeof t==="string"&&H.sha256(t)===r.sha256);ck("input bytes "+r.path,typeof t==="string"&&H.utf8(t).length===r.bytes);ck("input Git "+r.path,typeof t==="string"&&H.gitBlobOfText(t,H.utf8)===r.git_blob);}
 const hs=JSON.parse(f["complete_headers.json"]);ck("three complete headers",hs.length===3);
 for(const h of hs)ck("full header "+h.name,ins.declarations[h.name]?.header===h.full_text);
 const ds=JSON.parse(f["complete_definitions.json"]);ck("one full definition",ds.length===1);
 for(const d of ds)ck("full definition "+d.name,extract(src,d.name,"definition")===d.full_text);
 const reg=JSON.parse(f["registry.json"]);ck("registry audit equality",J(reg.endpoints.map(x=>x.name))===J(ins.audits));
 for(const e of reg.endpoints)ck("registry header "+e.name,ins.declarations[e.name]?.header===e.full_header);
 const ss=dep.suppliers,sm=new Map(ss.map(x=>[x.module,x]));
 ck("33 complete suppliers",ss.length===33);ck("18 exact accepted tuples",ss.filter(x=>x.accepted_tuple).length===18);ck("15 explicit source-only suppliers",ss.filter(x=>!x.accepted_tuple).length===15);
 for(const s of ss){const t=f[s.path];ck("supplier SHA "+s.module,H.sha256(t)===s.sha256);ck("supplier bytes "+s.module,H.utf8(t).length===s.bytes);ck("supplier Git "+s.module,H.gitBlobOfText(t,H.utf8)===s.git_blob);ck("supplier imports "+s.module,J(H.inspectLeanSource(t).imports)===J(s.imports));
  if(s.accepted_tuple)ck("accepted full tuple "+s.module,J(by.get(s.module))===J(s.accepted_tuple));
  else {ck("pending absent from accepted core "+s.module,!by.has(s.module)&&s.status==="SOURCE_ONLY_NATIVE_PENDING");
   if(s.independent_peer){const p=s.independent_peer,t=f[p.path];ck("full prior peer "+s.module,H.sha256(t)===p.sha256&&H.gitBlobOfText(t,H.utf8)===p.git_blob&&JSON.parse(t).status.startsWith("PASS"));}
   else ck("explicit outstanding peer "+s.module,s.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSameJ"&&s.independent_review_status==="ASSIGNED_CAP_PENDING");}}
 const apis=JSON.parse(f["api_contracts.json"]);ck("16 full contracts",apis.length===16);
 for(const a of apis){const s=sm.get(a.module),t=f[s.path];ck("contract source "+a.name,H.sha256(t)===a.source_sha256&&H.gitBlobOfText(t,H.utf8)===a.source_git_blob);ck("contract exact span "+a.name,extract(t,a.name,a.kind)===a.full_text);}
 const old=f[sm.get("P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSameJ").path];
 const h1=extract(src,"returning_phase43_two_trailing_sources","header").replace("returning_phase43_two_trailing_sources","returning_phase43_two_same_j").replace("TwoSameJTrace Q ∧ TwoTrailingTrace Q :=","TwoSameJTrace Q :=");
 const h2=extract(src,"returning_phase12_two_second9_two_trailing_sources","header").replace("returning_phase12_two_second9_two_trailing_sources","returning_phase12_two_second9_two_same_j").replace("TwoSameJTrace Q ∧ TwoTrailingTrace Q :=","TwoSameJTrace Q :=");
 ck("physical header extends exact full prior",h1===extract(old,"returning_phase43_two_same_j","header"));
 ck("original terminal header extends exact full prior",h2===extract(old,"returning_phase12_two_second9_two_same_j","header"));
 ck("same original 33-field witness retained",src.includes("have hkeep := hwords")&&src.includes("exact ⟨hkeep,hcut50,hcut52,p,R,X,J,Y,S,"));
 ck("p is actual same J reverse port",src.includes("p=exitCarry J.reverse 1")&&src.includes("rw [← hpdef] at hh"));
 ck("whole phase50 arguments",src.includes("(9::R) (18::X) (15::J) hD hX0 hDf hX0word hmap50"));
 ck("whole phase52 arguments",src.includes("(15::J) ((10+p)::Y) ((7+p)::S) hJ0 hY0 hJ0f hY0word hmap52"));
 ck("phase50 full terminal16 retained",src.includes("phase50SevenResidual (18::X) 15=(15::J)++[16]"));
 ck("phase52 full terminal10 retained",src.includes("phase52FifteenResidual ((10+p)::Y)=((7+p)::S)++[10]"));
 ck("actual whole forward0 outlet0 derived",src.includes("have hDf : exitCarry (9::R) 0=0")&&src.includes("using hRf"));
 ck("actual whole forward0 outlet1 derived",src.includes("have hJ0f : exitCarry (15::J) 0=1")&&src.includes("using hJf"));
 ck("literal physical tail maps",src.includes("Phase50TrailingSources (Q 49).tail (Q 50).tail")&&src.includes("Phase52TrailingSources (Q 51).tail (Q 52).tail"));
 ck("both complete raw records retained",src.includes("h49,h50,h51,h52,h53,hpdef,hp,hraw50,hraw52"));
 ck("physical K3 endpoint not invoked",!src.includes("returning_phase43_three_"));
 ck("all old physical result retained",src.includes("exact ⟨hprior,hnew.2⟩"));
 ck("original P and terminal2 retained",src.includes("(P : List Nat) (hrow12 : Q 12=P++[2])")&&src.includes("exact ⟨hprior.1,hprior.2,hnew.2⟩"));
 const seenA=new Set(),seenP=new Set(),runtime=new Set(),missing=new Set();
 function visit(m){if(seenA.has(m)||seenP.has(m)||runtime.has(m)||missing.has(m))return;if(by.has(m)){seenA.add(m);by.get(m).imports.forEach(visit);}else if(sm.has(m)){seenP.add(m);sm.get(m).imports.forEach(visit);}else if(!m.startsWith("P196."))runtime.add(m);else missing.add(m);}
 ins.imports.forEach(visit);const r=JSON.parse(f["reachability.json"]);
 ck("279 exact accepted reachable modules",seenA.size===279&&J([...seenA].sort())===J(r.accepted_modules));
 ck("15 exact pending reachable modules",seenP.size===15&&J([...seenP].sort())===J(r.pending_modules));
 ck("runtime imports exact",J([...runtime].sort())===J(r.runtime_imports));
 ck("no missing project module",missing.size===0&&r.missing_project_modules.length===0);
 const cap=JSON.parse(f["adopted_peers/three_trailing_env_peer.json"]);ck("full687 independent raw peer adopted",cap.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&cap.validation.checks===687&&cap.subject.source_sha256==="63b41f818ae133e97c1f0257776480786b37294cd1f89c4ecc56c6d5844ef14f");
 ck("raw supplier full peer hash",H.sha256(f["adopted_peers/three_trailing_env_peer.json"])==="9c2ff6db585f76f46184fbff1735a235730e32103e31c781449aa276e446f4fb");
 const report=JSON.parse(f["author_review.json"]);ck("author review not independent",report.status==="PASS_AUTHOR_SOURCE_MATHEMATICS_AND_API_NATIVE_PENDING"&&report.bodies_read===3&&report.compiler_calls===0&&report.raw_reproofs===0);
 const failures=results.filter(x=>!x.pass);
 return {status:failures.length?"FAIL":"PASS_DATA_ONLY",checks:results.length,failures,results,execution:"CLOUD_V8_TEXT_HASH_API_ONLY"};
}
