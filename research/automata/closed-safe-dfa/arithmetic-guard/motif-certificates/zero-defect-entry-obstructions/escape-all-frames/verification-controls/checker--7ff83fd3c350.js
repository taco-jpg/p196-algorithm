const checkEscapeAllFrames = function checkEscapeAllFrames(D,H){
 const checks=[];const test=(label,ok)=>checks.push({label,ok:!!ok});
 const source=D.source.raw,driver=D.driver.raw,mod=D.module,providers=D.providers.providers;
 const resolve=(o,p)=>p.reduce((v,k)=>v?.[k],o);
 test("source whole identity",H.equal(H.textPin(source),D.source.pin));
 test("driver whole identity",H.equal(H.textPin(driver),D.driver.pin));
 for(const[tag,w]of Object.entries(D.documents))test(tag+" complete JSON identity",H.equal(H.textPin(w.raw),w.pin));
 const decl=D.declarations.declarations,types=D.types.types,contracts=D.contracts.contracts,sdk=D.SDK.contracts,closure=D.closure;
 test("ten complete declarations",decl.length===10);
 test("one public declaration",decl.filter(x=>!x.private).length===1);
 test("nine private declarations",decl.filter(x=>x.private).length===9);
 test("one direct qualified import",H.equal(source.split("\n").filter(l=>/^import /.test(l)),["import P196.OriginalMotifZeroDefectEntry"]));
 test("one imported-driver import",H.equal(driver.split("\n").filter(l=>/^import /.test(l)),["import "+mod]));
 const stripped=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 test("no unproved/custom axiom/evaluator tokens",!/\b(sorry|admit|axiom|native_decide|unsafe|axiomatize)\b/.test(stripped.replace(/#print axioms[^\n]*/g,"")));
 test("no source executable eval commands",!/#eval|#reduce|run_tac|Lean\.ofReduceBool/.test(stripped));
 const audits=source.split("\n").filter(l=>/^#print axioms /.test(l)).map(l=>l.slice(14));
 const driverAudits=driver.split("\n").filter(l=>/^#print axioms /.test(l)).map(l=>l.slice(14));
 test("one source audit",audits.length===1);
 test("source audit exact public declaration",H.equal(audits,decl.filter(x=>!x.private).map(x=>x.qualified_name)));
 test("driver audits literal ordered source",H.equal(audits,driverAudits));
 test("type-packet audits literal ordered source",H.equal(audits,D.types.ordered_axiom_audits));
 for(const r of decl){
   const actual=source.slice(r.source_start_utf16,r.source_end_utf16);
   test(r.name+" full declaration slice",actual===r.full_declaration);
   test(r.name+" complete header prefix",actual.startsWith(r.full_header));
   test(r.name+" declaration hash",H.equal(H.textPin(actual),r.declaration_identity));
   test(r.name+" header hash",H.equal(H.textPin(r.full_header),r.header_identity));
   test(r.name+" exact source pin",H.equal(r.source,D.source.pin));
   test(r.name+" exact byte start",H.textPin(source.slice(0,r.source_start_utf16)).bytes===r.source_start_byte);
   test(r.name+" exact byte end",H.textPin(source.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
 }
 test("one full public imported type",types.length===1);
 for(const r of types){
   const d=decl.find(x=>x.qualified_name===r.qualified_name);
   test(r.name+" complete source type",d?.full_header===r.complete_source_type);
   test(r.name+" exact imported example slice",driver.slice(r.driver_start_utf16,r.driver_end_utf16)===r.complete_imported_example);
   test(r.name+" exact imported type identity",H.equal(H.textPin(r.complete_imported_type),r.type_identity));
   test(r.name+" exact imported example identity",H.equal(H.textPin(r.complete_imported_example),r.example_identity));
   test(r.name+" full explicit theorem application",r.complete_imported_example.endsWith("@"+r.qualified_name));
   test(r.name+" all general Frame/exponent hypotheses",["∀ (a b : Frame) (k : Nat)","a.motif ≠ []","a.word k = (⟨[17,9,9,10,9,8], none⟩ : Word)","centralDefect a = 0","¬ Nonempty (MotifEdge a b)"].every(x=>r.complete_imported_type.includes(x)));
 }
 test("literal full right-cap reconstruction",source.includes("escapePairs.drop (a.left.length + a.motif.length * (k + 1)) = a.right"));
 test("literal true-center reconstruction",source.includes("have hcenter : a.center = none := congrArg Word.center hWord"));
 test("bounds retain nonempty motif and exact Word",decl.find(x=>x.name==="cut_bounds").full_header.includes("(hNonempty : a.motif ≠ []) (hWord : a.word k = escapeWord)"));
 const finite=decl.find(x=>x.name==="finite_cut_obstruction").full_declaration;
 test("finite theorem exactly Fin7 triple",finite.includes("∀ l m k : Fin 7"));
 test("finite theorem keeps complete predicate",[".motif ≠ []","word k.val = escapeWord","centralDefect (cutFrame l.val m.val k.val) = 0","lowCarry (lowCarry 0"].every(x=>finite.includes(x)));
 test("finite proof is written ordinary decide only",finite.endsWith(":= by\n  decide"));
 const pub=decl.find(x=>!x.private).full_declaration;
 test("public proof derives both actual low-carry equalities",pub.includes("path_low e.prefixPath")&&pub.includes("path_low e.loop")&&pub.includes("rw [hprefix]"));
 test("public proof applies reconstruction before contradiction",pub.includes("rw [← frame_reconstruct a k hWord] at htest")&&pub.endsWith("exact htest hNonempty hWord hZero hclosed"));
 for(const r of contracts){
   const w=D.contracts.whole_sources.find(x=>x.module===r.module),q=r.current_qualification,actual=resolve(D.providers,q.path);
   test(r.qualified_name+" whole source present",!!w);
   test(r.qualified_name+" complete source slice",w?.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
   test(r.qualified_name+" full header identity",H.equal(H.textPin(r.full_header),r.header_identity));
   test(r.qualified_name+" full declaration identity",H.equal(H.textPin(r.full_declaration),r.declaration_identity));
   test(r.qualified_name+" public supplier",r.private===false);
   test(r.qualified_name+" current module locator",actual?.module===r.module&&q.path[1]>=0);
   test(r.qualified_name+" current source locator",H.equal(actual?.source,r.source));
 }
 for(const w of D.contracts.whole_sources){
   test(w.module+" full supplier hash",H.equal(H.textPin(w.full_source_utf8),w.source));
   test(w.module+" complete qualified supplier row",H.equal(resolve(D.providers,w.current_qualification.path),w.current_qualification.complete_original_scope));
 }
 for(const r of sdk){
   const w=D.SDK.whole_sources.find(x=>x.module===r.module);
   test(r.qualified_name+" official whole source present",!!w);
   test(r.qualified_name+" official full extent",w?.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
   test(r.qualified_name+" official header prefix",r.full_declaration.startsWith(r.full_header));
   test(r.qualified_name+" official declaration identity",H.equal(H.textPin(r.full_declaration),r.declaration_identity));
   test(r.qualified_name+" official header identity",H.equal(H.textPin(r.full_header),r.header_identity));
   test(r.qualified_name+" official byte start",H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte);
   test(r.qualified_name+" official release pinned",r.official_url.includes("/v4.19.0/"));
 }
 for(const w of D.SDK.whole_sources)test(w.module+" official whole text hash",H.equal(H.textPin(w.full_source_utf8),w.source));
 test("SDK has ordinary finite quantifier instances",["Nat.decidableBallLT","Nat.decidableForallFin"].every(n=>sdk.some(r=>r.qualified_name===n)));
 test("Fin leading attribute retained",sdk.find(r=>r.qualified_name==="Fin").full_header.startsWith("@[pp_using_anonymous_constructor]"));
 test("17 current modules",closure.nodes.length===17);
 test("own current root",closure.root===mod&&closure.nodes.at(-1).module===mod);
 test("16 qualified no pending imported parents",closure.counts.qualified_imported===16&&closure.counts.pending_imported===0);
 for(const n of closure.nodes){
   test(n.module+" complete module text hash",H.equal(H.textPin(n.full_source_utf8),n.source));
   test(n.module+" complete direct imports",H.equal(n.imports,n.full_source_utf8.split("\n").filter(l=>/^import /.test(l)).map(l=>l.slice(7).trim())));
   if(n.module===mod){test(n.module+" own source-only status",n.status==="OWN_SOURCE_ONLY_UNCOMPILED"&&n.object===null&&n.qualification===null);continue;}
   const q=n.qualification,j=providers.findIndex(r=>r.module===n.module),actual=resolve(D.providers,q.path);
   test(n.module+" module-based current index",j>=0&&H.equal(q.path,["providers",j]));
   test(n.module+" current authority exact",H.equal(q.authority,D.authority.providers));
   test(n.module+" complete provider row",H.equal(actual,q.complete_original_scope));
   test(n.module+" current source",H.equal(actual?.source,n.source));
   test(n.module+" current object",H.equal(actual?.object,n.object));
   test(n.module+" qualified current status",n.status==="EXACT_ADOPTED153_PROVIDER");
 }
 for(const e of closure.edges)test(e.from+" import "+e.to+" topological edge",closure.topological_order.indexOf(e.to)>=0&&closure.topological_order.indexOf(e.to)<closure.topological_order.indexOf(e.from));
 for(const r of D.reuse.adapters){test(r.name+" whole literal donor body",r.own.full_declaration===r.donor.full_declaration);test(r.name+" complete literal donor header",r.own.full_header===r.donor.full_header);test(r.name+" local copy no imported private name",r.compiled_dependency===false);}
 test("full source addition exact",D.addition.after.source_utf8===source);
 test("full driver addition exact",D.addition.after.driver_utf8===driver);
 test("complete empty-before inverse",D.addition.before.source_utf8===""&&D.addition.before.driver_utf8==="");
 const si=D.syntax_inverse;
 test("comment-only whole inverse forward",si.before.full_source_utf8.replace(si.edit.before,si.edit.after)===source);
 test("comment-only whole inverse backward",source.replace(si.edit.after,si.edit.before)===si.before.full_source_utf8);
 test("comment correction changes one byte only",si.before.source.bytes===D.source.pin.bytes+1);
 test("comment correction leaves driver literal",H.equal(si.driver,D.driver.pin));
 test("current153 retains every old145 provider",D.old_providers.providers.every(r=>H.equal(r,providers.find(p=>p.module===r.module))));
 for(const[tag,o]of Object.entries({closure,contracts:D.contracts,reuse:D.reuse})){
   let invalid=0;function walk(v){if(v&&typeof v==="object"){if(Array.isArray(v)&&v[0]==="providers"&&(!Number.isInteger(v[1])||v[1]<0||v[1]>=providers.length))invalid++;Object.values(v).forEach(walk);}}walk(o);test(tag+" no invalid provider locator",invalid===0);
 }
 return{schema:"P196_ESCAPE_ALL_FRAMES_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(r=>!r.ok),counts:{declarations:10,types:1,audits:1,project_contracts:contracts.length,SDK_contracts:sdk.length,qualified_parents:16,pending_parents:0},finite_proposition_evaluated:false,native_invocations:0,source_invocations:0,driver_invocations:0,JS_grid_invocations:0};
};
