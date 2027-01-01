function reviewSemanticPacket(A,D,T,C,S,L,source,driver,providers,pins,H,pending={}){
 const checks=[],findings=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};const eq=(n,a,b)=>ck(n,H.equal(a,b)),ws=x=>x.replace(/\s+/g," ").trim();
 const imports=x=>[...x.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 eq("whole source identity",H.textPin(source),A.subject.source);eq("whole driver identity",H.textPin(driver),A.subject.driver);
 eq("API whole source literal",A.whole_source_utf8,source);eq("API whole driver literal",A.complete_public_type_driver.whole_utf8,driver);eq("type packet whole driver",T.whole_driver_utf8,driver);
 eq("API declaration document",A.declaration_document,pins.declarations);eq("API public type document",A.public_type_document,pins.types);eq("API project contract document",A.contract_document,pins.contracts);eq("API SDK document",A.standard_library_reuse.document,pins.sdk);eq("API closure document",A.complete_source_closure,pins.closure);eq("API current providers",A.current_authority.providers,pins.providers);
 eq("complete declaration table",A.own_declarations,D.declarations);eq("complete public type table",A.public_types,T.types);
 eq("source declaration names",[...source.matchAll(/^(?:private )?(?:theorem|def|structure|inductive) ([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),D.declarations.map(x=>x.name));
 eq("all public names represented",D.declarations.filter(x=>!x.private).map(x=>x.qualified_name),T.types.map(x=>x.qualified_name));
 function declaration(x,raw,label){const n=label+" "+x.qualified_name;ck("whole owner "+n,typeof raw==="string");if(typeof raw!=="string")return;eq("exact declaration range "+n,raw.slice(x.source_start_utf16,x.source_end_utf16),x.full_declaration);eq("header identity "+n,H.textPin(x.full_header),x.header_identity);eq("declaration identity "+n,H.textPin(x.full_declaration),x.declaration_identity);ck("complete literal header "+n,x.full_declaration.startsWith(x.full_header));if(x.source_start_byte!==undefined){eq("UTF8 start "+n,H.utf8(raw.slice(0,x.source_start_utf16)).length,x.source_start_byte);eq("UTF8 end "+n,H.utf8(raw.slice(0,x.source_end_utf16)).length,x.source_end_byte);}}
 for(const x of D.declarations){eq("own source "+x.qualified_name,x.source,A.subject.source);declaration(x,source,"own");}
 for(const x of T.types){const z=D.declarations.find(y=>y.qualified_name===x.qualified_name),n=x.qualified_name;eq("public source header "+n,x.full_source_header,z.full_header);eq("public type identity "+n,H.textPin(x.full_public_type),x.type_identity);eq("imported example identity "+n,H.textPin(x.full_imported_example),x.example_identity);ck("complete example present "+n,driver.includes(x.full_imported_example));eq("complete imported type matches source "+n,ws(x.full_imported_type ?? x.full_imported_example.slice('example : '.length,x.full_imported_example.lastIndexOf(':=')).trim()),ws(x.full_public_type));if(x.driver_start_utf16!==undefined)eq("driver exact example range "+n,driver.slice(x.driver_start_utf16,x.driver_end_utf16),x.full_imported_example);let h=z.full_header.slice((z.kind+" "+z.name+" ").length),depth=0,at=-1;for(let i=0;i<h.length;i++){if("({[".includes(h[i]))depth++;else if(")}]".includes(h[i]))depth--;else if(h[i]===":"&&depth===0){at=i;break;}}ck("complete source binder separator "+n,at>=0);eq("all source binders retained "+n,ws("∀ "+h.slice(0,at).trimEnd()+","+h.slice(at+1)),ws(x.full_public_type));}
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

function reviewMeasuredRepair(kind,base,oldA,A,inv,source,driver,pins,H){
 const checks=base.checks.slice(),findings=base.findings.slice();
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push({check:name});};
 const eq=(name,a,b)=>ck(name,H.equal(a,b));
 const cycle=kind==="cycle",before=cycle?inv.old_full_source_utf8:inv.whole_before_utf8,after=cycle?inv.new_full_source_utf8:inv.whole_after_utf8;
 eq("inverse whole original source",H.textPin(before),oldA.subject.source);
 eq("inverse whole repaired source",H.textPin(after),A.subject.source);
 eq("exact source after inverse",after,source);
 eq("unchanged whole driver pin",A.subject.driver,oldA.subject.driver);
 const regions=cycle?inv.regions:inv.ordered_edits;
 eq("exactly one measured repair region",regions.length,1);
 let fwd=before,rev=after,shift=0;
 for(const r of regions){
  const n=cycle?r.start_utf16:r.character_offset,old=cycle?r.before_utf8:r.before,fresh=cycle?r.after_utf8:r.after;
  eq("original source repair slice",before.slice(n,n+old.length),old);
  eq("repaired source repair slice",after.slice(n,n+fresh.length),fresh);
  fwd=fwd.slice(0,n+shift)+fresh+fwd.slice(n+shift+old.length);shift+=fresh.length-old.length;
  rev=rev.slice(0,n)+old+rev.slice(n+fresh.length);
 }
 eq("forward whole inverse",fwd,after);eq("backward whole inverse",rev,before);
 eq("all original declaration headers",A.own_declarations.map(x=>x.full_header),oldA.own_declarations.map(x=>x.full_header));
 const changed=A.own_declarations.filter((x,i)=>x.full_declaration!==oldA.own_declarations[i].full_declaration);
 eq("one changed complete declaration",changed.length,1);
 eq("exact changed theorem",changed.map(x=>x.name),[cycle?"zero_defect_return_requires_negative_probe":"centralDefect_zero_iff_commutation"]);
 eq("all public type statements unchanged",A.public_types.map(x=>x.full_type||x.full_header||x.type),oldA.public_types.map(x=>x.full_type||x.full_header||x.type));
 ck("no proof placeholder or custom axiom",!/\b(?:sorry|admit|native_decide|sorryAx)\b|^\s*(?:axiom|opaque)\s/m.test(source));
 if(cycle){
  ck("expanded scale before zero-trace rewrite",source.includes("change 0 < weightedCarryTrace ((10 : Int) ^ (f 0).motif.length) f h g p at hp\n  rw [hz] at hp\n  omega"));
 }else{
  ck("explicit same-local-center coefficient equality",source.includes("have hv : coefficientValue (f.motif ++ M) =\n        coefficientValue (M ++ f.motif.reverse) :=\n      congrArg coefficientValue hs"));
  ck("exact value-defect subtraction rewrite",source.includes("rw [hdef, hv, Int.sub_self]"));
 }
 return{comparisons:checks.length,checks,findings,measured_changed_theorem:changed.map(x=>x.name)};
}
