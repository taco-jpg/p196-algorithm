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
function reviewZeroEntryRoot(A,D,T,C,S,L,source,driver,providers,pins,H,pending,peers,addition,current){
 const r=reviewSemanticPacket(A,D,T,C,S,L,source,driver,providers,pins,H,pending);
 const ck=(n,p)=>r.checks.push({name:"ROOT "+n,pass:!!p}),eq=(n,a,b)=>ck(n,H.equal(a,b));
 const t=T.types[0],body=D.declarations[0].full_declaration;
 eq("single exact endpoint",T.types.map(x=>x.qualified_name),["P196.OriginalMotifZeroEntryObstruction.literal_zero_entry_not_base_safe_certificate"]);
 eq("single exact source audit",A.ordered_audits,T.types.map(x=>x.qualified_name));
 ck("all frame and exponent binders retained",t.full_public_type.includes("{p : Nat} (C : BaseSafeMotifCertificate p)")&&t.full_public_type.includes("(i : Fin p) (k : Nat)"));
 ck("nonempty premise explicit",t.full_public_type.includes("(hNonempty : (C.frame i).motif ≠ [])"));
 ck("zero defect premise explicit",t.full_public_type.includes("(hZero : centralDefect (C.frame i) = 0)"));
 ck("complete literal row22 Word conclusion",t.full_public_type.endsWith("(C.frame i).word k ≠ (⟨[4,4,9,17,11,11], none⟩ : Word)"));
 ck("no new structures or hidden constants",A.counts.structures===0&&!/^\s*(?:axiom|constant|opaque|structure)\b/m.test(source));
 ck("nonempty transported by exact motif length",body.split("rw [edge_motif_length").length===3);
 ck("zero defect transported through both actual edges",body.includes("motif_edge_zero_defect (C.edge i) hNonempty hZero")&&body.includes("motif_edge_zero_defect (C.edge (C.next i)) hNonempty1 hZero1"));
 ck("first and second exact original soundness",body.includes("(motif_edge_sound (C.edge i) k).2")&&body.includes("(motif_edge_sound (C.edge (C.next i))"));
 ck("both independent gains retained",body.includes("((k + (C.edge i).added) + (C.edge (C.next i)).added)"));
 ck("exact inherited two step endpoint",body.includes("actual196_two_step_fixed_boundary_dead_end")&&body.includes("(hSteps 0).2.2.2.2"));
 ck("exact escape Word used",body.includes("⟨[17,9,9,10,9,8], none⟩"));
 ck("third supplied edge consumed",body.includes("⟨C.edge (C.next (C.next i))⟩"));
 ck("no returned cycle premise",!/\b(?:return|period|cycle)\b/.test(t.full_public_type));
 ck("no local finite cut enumeration repeated",!/\b(?:decide|native_decide|fin_cases|interval_cases)\b/.test(body));
 eq("whole added source",addition.after.source_utf8,source);eq("whole added driver",addition.after.driver_utf8,driver);
 eq("empty before source",addition.before.source_utf8,"");eq("empty before driver",addition.before.driver_utf8,"");
 eq("addition source identity",addition.subject.source,A.subject.source);eq("addition driver identity",addition.subject.driver,A.subject.driver);
 eq("current exact excluded-source pin",A.current_authority.context,H.textPin(JSON.stringify(current,null,2)+"\n"));
 ck("consumer source has not entered native",!current.excluded_source_ids.includes(A.subject.source.git_blob));
 ck("exact qualified and pending counts",A.counts.qualified_providers===21&&A.counts.pending_parents===2&&L.nodes.length===24);
 ck("exact public type and audit counts",A.counts.public_types===1&&A.counts.ordered_audits===1);
 for(const [m,p] of Object.entries(pending)){
   const peer=peers[m],node=L.nodes.find(x=>x.module===m);
   ck("closed distinct peer "+m,peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");
   eq("peer source "+m,peer.subject.source,p.source);eq("peer driver "+m,peer.subject.driver,p.driver);eq("peer API "+m,peer.subject.API,p.API);
   eq("peer whole identity "+m,H.textPin(JSON.stringify(peer,null,2)+"\n"),p.peer);
   eq("whole closure pending qualification "+m,node.qualification,p);
   ck("pending source has not entered native "+m,!current.excluded_source_ids.includes(p.source.git_blob));
   ck("pending parent has no compiled object "+m,node.object==null);
 }
 r.schema="P196_ZERO_ENTRY_OBSTRUCTION_ROOT_COMPLETE_PEER_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);return r;
}
