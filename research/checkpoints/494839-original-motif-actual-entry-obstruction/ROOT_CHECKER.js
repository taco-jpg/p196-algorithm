function reviewSemanticPacket(A,D,T,C,S,L,source,driver,providers,pins,H,pending={}){
 const checks=[],findings=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};const eq=(n,a,b)=>ck(n,H.equal(a,b)),ws=x=>x.replace(/\s+/g," ").trim();
 const imports=x=>[...x.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 eq("whole source identity",H.textPin(source),A.subject.source);eq("whole driver identity",H.textPin(driver),A.subject.driver);
 eq("API whole source literal",A.whole_source_utf8,source);eq("API whole driver literal",A.complete_public_type_driver.whole_utf8,driver);eq("type packet whole driver",T.whole_driver_utf8,driver);
 eq("API declaration document",A.declaration_document,pins.declarations);eq("API public type document",A.public_type_document,pins.types);eq("API project contract document",A.contract_document,pins.contracts);eq("API SDK document",A.standard_library_reuse.document,pins.sdk);eq("API closure document",A.complete_source_closure,pins.closure);eq("API current providers",A.current_authority.providers,pins.providers);
 eq("complete declaration table",A.own_declarations,D.declarations);eq("complete public type table",A.public_types,T.types);
 eq("source declaration names",[...source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").matchAll(/^(?:private )?(?:theorem|def|structure|inductive) ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),D.declarations.map(x=>x.name));
 eq("all public names represented",D.declarations.filter(x=>!x.private).map(x=>x.qualified_name),T.types.map(x=>x.qualified_name));
 function declaration(x,raw,label){const n=label+" "+x.qualified_name;ck("whole owner "+n,typeof raw==="string");if(typeof raw!=="string")return;eq("exact declaration range "+n,raw.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);eq("header identity "+n,H.textPin(x.full_header),x.header_identity);eq("declaration identity "+n,H.textPin(x.full_declaration),x.declaration_identity);ck("complete literal header "+n,x.full_declaration.startsWith(x.full_header));if(x.source_start_byte!==undefined){eq("UTF8 start "+n,H.utf8(raw.slice(0,x.source_start_utf16)).length,x.source_start_byte);eq("UTF8 end "+n,H.utf8(raw.slice(0,x.source_end_utf16)).length,x.source_end_byte);}}
 for(const x of D.declarations){eq("own source "+x.qualified_name,x.source,A.subject.source);declaration(x,source,"own");}
 for(const x of T.types){const z=D.declarations.find(y=>y.qualified_name===x.qualified_name),n=x.qualified_name;eq("public source header "+n,x.full_source_header,z.full_header);eq("public type identity "+n,H.textPin(x.full_public_type),x.type_identity);eq("imported example identity "+n,H.textPin(x.full_imported_example),x.example_identity);ck("complete example present "+n,driver.includes(x.full_imported_example));eq("complete imported type matches source "+n,ws(x.full_imported_type ?? x.full_imported_example.slice('example : '.length,x.full_imported_example.lastIndexOf(':=')).trim()),ws(x.full_public_type));if(x.driver_start_utf16!==undefined)eq("driver exact example range "+n,driver.slice(x.driver_start_utf16,x.driver_end_utf16),x.full_imported_example);let h=z.full_header.slice(((z.kind==="definition"?"def":z.kind)+" "+z.name+" ").length),depth=0,at=-1;for(let i=0;i<h.length;i++){if("({[".includes(h[i]))depth++;else if(")}]".includes(h[i]))depth--;else if(h[i]===":"&&depth===0){at=i;break;}}ck("complete source binder separator "+n,at>=0);eq("all source binders retained "+n,ws("∀ "+h.slice(0,at).trimEnd()+","+h.slice(at+1)),ws(x.full_public_type));}
 const audit=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),qual=n=>n.includes(".")?n:A.subject.namespace+"."+n;
 eq("source ordered audits",audit(source).map(qual),A.ordered_audits);eq("driver ordered audits",audit(driver).map(qual),A.ordered_audits);
 ck("ordinary proof source without placeholders",!/(?:^|\s)(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|opaque)\b|^\s*#(?:eval|reduce)\b/m.test(source+"\n"+driver));
 const suppliers=new Map();for(const x of C.whole_suppliers){eq("whole project supplier "+x.module,H.textPin(x.full_source_utf8),x.source);suppliers.set(x.source.git_blob,x.full_source_utf8);const r=providers.providers.find(y=>y.module===x.module),p=pending[x.module];ck("supplier qualified or reviewed selected parent "+x.module,!!r||!!p);if(r)eq("qualified supplier identity "+x.module,x.source,r.source);else if(p)eq("pending supplier identity "+x.module,x.source,p.source);}
 for(const x of C.contracts)declaration(x,suppliers.get(x.source.git_blob),"project");
 eq("direct contract table",A.direct_defining_contracts,C.contracts);
 const sdk=new Map();for(const x of S.whole_sources){eq("whole official SDK "+x.module,H.textPin(x.full_source_utf8),x.source);ck("literal official version "+x.module,/^https:\/\/(?:github\.com\/leanprover\/lean4\/blob|raw\.githubusercontent\.com\/leanprover\/lean4)\/v4\.19\.0\/src\//.test(x.official_url));sdk.set(x.source.git_blob,x.full_source_utf8);}
 for(const x of S.contracts)declaration(x,sdk.get(x.source.git_blob),"SDK");
 const nodes=new Map(L.nodes.map(x=>[x.module,x]));for(const x of L.nodes){eq("whole closure source "+x.module,H.textPin(x.full_source_utf8),x.source);eq("whole closure imports "+x.module,imports(x.full_source_utf8),x.imports);for(const im of x.imports)ck("project closure edge "+x.module+" -> "+im,!im.startsWith("P196.")||nodes.has(im));if(x.module===A.subject.module){eq("own closure source",x.source,A.subject.source);ck("own source has no qualified object",!x.object);continue;}const r=providers.providers.find(y=>y.module===x.module),p=pending[x.module];ck("every external node qualified or selected parent "+x.module,!!r||!!p);if(r){eq("qualified closure source "+x.module,x.source,r.source);eq("qualified closure object "+x.module,x.object,r.object);eq("qualified closure imports "+x.module,x.imports,r.imports);eq("current closure authority "+x.module,x.qualification.authority,pins.providers);let row=providers;for(const k of x.qualification.path)row=row[k];eq("qualified row locator "+x.module,row,r);}else if(p){eq("pending closure source "+x.module,x.source,p.source);ck("pending object absent "+x.module,!x.object);}}
 return{comparisons:checks.length,checks,findings};
}
function reviewActualEntryRoot(A,D,T,C,S,L,providers,pins,H,parents,peers,addition,current){
 const P={...A,complete_public_type_driver:{whole_utf8:A.complete_public_type_driver}};
 const r=reviewSemanticPacket(P,D,T,C,S,L,A.whole_source_utf8,A.complete_public_type_driver,providers,pins,H,parents);
 const ck=(name,pass)=>r.checks.push({name:"ROOT "+name,pass:!!pass}),eq=(n,a,b)=>ck(n,H.equal(a,b));
 const full=n=>D.declarations.find(x=>x.name===n).full_declaration,types=T.types.map(x=>x.full_public_type);
 eq("two exact endpoints",T.types.map(x=>x.qualified_name),["P196.OriginalMotifActualEntryObstruction.actual196_attached_no_escape_word","P196.OriginalMotifActualEntryObstruction.literal_entry_not_base_safe_certificate"]);
 eq("two exact ordered audits",A.ordered_audits,T.types.map(x=>x.qualified_name));
 ck("arbitrary original finite dynamics",types[0].includes("{p : Nat} (C : MotifDynamics p) (i : Fin p) (k n : Nat)"));
 ck("exact numeric actual orbit premise",types[0].includes("(hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)"));
 ck("complete escape Word conclusion",types[0].includes("(C.frame i).word k ≠ (⟨[17,9,9,10,9,8], none⟩ : Word)"));
 ck("no extra defect nonempty return safety premise",!/(?:centralDefect|hNonempty|hreturn|BaseSafe)/.test(types[0]));
 ck("second exact original certificate binders",types[1].includes("{p : Nat} (C : BaseSafeMotifCertificate p) (i : Fin p) (k : Nat)"));
 ck("second no extra premise",!/(?:hNonempty|centralDefect|hreturn|hactual|hEntry)/.test(types[1]));
 ck("second literal row22 conclusion",types[1].includes("(C.frame i).word k ≠ (⟨[4,4,9,17,11,11], none⟩ : Word)"));
 const first=full("actual196_attached_no_escape_word"),second=full("literal_entry_not_base_safe_certificate");
 for(const term of ["actual196_attached_motif_mass_pos C i k n hactual","rw [hEmpty, List.sum_nil] at hPositive","escape_edge_target_motif_zero","motif_state_value C i k 1","C (C.next i) (k + (C.edge i).added) (n + 1) hNextActual","rw [hZero] at hNextPositive"])ck("exact actual one-step interface "+term,first.includes(term));
 for(const term of ["let D : MotifDynamics p := ⟨C.frame, C.next, C.edge⟩","actual196_two_step_fixed_boundary_dead_end","Lychrel196.orbit 196 22","(hSteps 0).2.2.2.2","motif_state_value D i k 2","((k + (C.edge i).added) + (C.edge (C.next i)).added)","24 hActual hEscape"])ck("exact actual two-step interface "+term,second.includes(term));
 ck("actual orbit addition used at both steps",first.includes("← LychrelCertificates.orbit_add")&&second.includes("← LychrelCertificates.orbit_add"));
 ck("no repeated finite trace or arithmetic enumeration",!/\b(?:decide|native_decide|fin_cases|interval_cases)\b/.test(first+second));
 eq("addition exact source",addition.after.source_utf8,A.whole_source_utf8);eq("addition exact driver",addition.after.driver_utf8,A.complete_public_type_driver);
 eq("addition empty source",addition.before.source_utf8,"");eq("addition empty driver",addition.before.driver_utf8,"");
 eq("addition source pin",addition.after.source,A.subject.source);eq("addition driver pin",addition.after.driver,A.subject.driver);
 ck("source not consumed",!current.excluded_source_ids.includes(A.subject.source.git_blob));
 ck("complete36 module closure",L.nodes.length===36&&A.counts.qualified_providers+A.counts.pending_parents+1===36);
 for(const [module,p]of Object.entries(parents)){
  const peer=peers[module],node=L.nodes.find(n=>n.module===module);
  ck("closed distinct parent "+module,peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
  eq("parent source "+module,peer.subject.source,p.source);eq("parent driver "+module,peer.subject.driver,p.driver);eq("parent API "+module,peer.subject.API,p.API);
  eq("whole peer identity "+module,H.textPin(JSON.stringify(peer,null,2)+"\n"),p.peer);for(const key of ["source","driver","API","peer","peer_status"])eq("closure parent "+key+" "+module,node.qualification[key],p[key]);eq("closure peer identity paths "+module,node.qualification.peer_subject_paths,p.peer_binding_paths);ck("closure parent no fabricated object "+module,node.object==null);
 }
 r.schema="P196_ACTUAL_ENTRY_OBSTRUCTION_ROOT_COMPLETE_PEER_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);return r;
}
