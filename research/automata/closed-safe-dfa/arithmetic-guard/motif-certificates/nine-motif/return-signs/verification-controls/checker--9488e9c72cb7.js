function runRepairChecks(d,H){
 const records=[];const ck=(topic,ok,detail=null)=>records.push({index:records.length,topic,pass:!!ok,...(ok?{}:{detail})});
 const eq=(a,b)=>H.equal(a,b);
 const ex=(function(raw,declaredName){
 const esc=declaredName.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:@\\[[^\\n]*\\][ \\t]*)?(?:(?:private|protected|noncomputable|unsafe|partial)\\s+)*(?:theorem|def|structure|inductive|abbrev|axiom)\\s+"+esc+"(?=[\\s{(:])","gm");
 const m=re.exec(raw);if(!m)throw Error("declaration not found "+declaredName);
 let start=m.index;
 const prev=raw.slice(0,start),attrStart=prev.lastIndexOf("\n@[")+1;
 if(attrStart>0){const a=prev.slice(attrStart);let d=0,ended=-1,str=false;for(let i=1;i<a.length;i++){if(a[i]==='"'&&a[i-1]!=="\\"){str=!str;continue;}if(str)continue;if(a[i]==="[")d++;if(a[i]==="]"){d--;if(d===0){ended=i+1;break;}}}if(ended>0&&a.slice(ended).trim()==="")start=attrStart;}
 const rest=raw.slice(m.index+m[0].length);
 const bound=/\n(?:\/-|@\[|#print|end(?:\s|$)|namespace\s|section(?:\s|$)|(?:@\[[^\n]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|def|structure|inductive|abbrev|axiom|instance|class|opaque)\b)/.exec(rest);
 let end=bound?m.index+m[0].length+bound.index:raw.length;
 while(end>start&&/\s/.test(raw[end-1]))end--;
 const declaration=raw.slice(start,end);
 let depth=0,str=false,sep=-1;for(let i=0;i<declaration.length;i++){const ch=declaration[i];if(ch==='"'&&declaration[i-1]!=="\\"){str=!str;continue;}if(str)continue;if("([{".includes(ch))depth++;if(")]}".includes(ch))depth--;if(depth===0){if(declaration.slice(i,i+2)===":="){sep=i;break;}if(/\s/.test(declaration[i-1]||" ")&&declaration.slice(i,i+5)==="where"&&!/[A-Za-z0-9_]/.test(declaration[i+5]||"")){sep=i;break;}if(ch==="|"&&(i===0||/[\n ]/.test(declaration[i-1]))){sep=i;break;}}}
 if(sep<0)throw Error("header boundary "+declaredName);
 const header=declaration.slice(0,sep).trimEnd();
 return{source_start_utf16:start,source_end_utf16:end,source_start_byte:H.textPin(raw.slice(0,start)).bytes,source_end_byte:H.textPin(raw.slice(0,end)).bytes,full_header:header,full_declaration:declaration,header_identity:H.textPin(header),declaration_identity:H.textPin(declaration)};
});
 const old=d.oldAPI,cur=d.API,src=d.source.raw,inv=d.inverse;
 ck("fresh source Git/SHA/bytes",eq(H.textPin(src),cur.subject.source));
 ck("literal imported driver bytes",cur.subject.full_driver_utf8===old.subject.full_driver_utf8);
 ck("literal imported driver identity",eq(H.textPin(cur.subject.full_driver_utf8),old.subject.driver));
 ck("measured source predecessor",eq(inv.before,old.subject.source));
 ck("whole source inverse before",inv.full_before_utf8===old.subject.full_source_utf8);
 ck("whole source inverse after",inv.full_after_utf8===src);
 let forward=inv.full_before_utf8;for(const r of inv.regions){ck("source delta "+r.index+" before slice",forward.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);ck("source delta "+r.index+" byte offset",H.textPin(forward.slice(0,r.start_utf16)).bytes===r.start_byte);forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);}
 ck("complete source inverse forward",forward===src);
 let reverse=src;for(const r of [...inv.regions].reverse()){ck("source delta "+r.index+" after slice",reverse.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}ck("complete source inverse reverse",reverse===old.subject.full_source_utf8);
 for(const a of cur.own_declarations){const b=old.own_declarations.find(x=>x.name===a.name),v=ex(src,a.name);ck("header retained "+a.name,a.full_header===b.full_header);ck("complete current declaration "+a.name,a.full_declaration===v.full_declaration);ck("source identity "+a.name,eq(a.source,cur.subject.source));ck("complete current extents "+a.name,["source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"].every(k=>a[k]===v[k]));ck("current declaration hashes "+a.name,eq(a.header_identity,v.header_identity)&&eq(a.declaration_identity,v.declaration_identity));if(!inv.changed_declarations.includes(a.name))ck("unaffected body literal "+a.name,a.full_declaration===b.full_declaration);}
 ck("declaration packet equals API",eq(d.declarations.declarations,cur.own_declarations));
 for(const a of cur.public_types){const b=old.public_types.find(x=>x.name===a.name),v=ex(src,a.name);ck("public complete type retained "+a.name,["complete_source_type","complete_imported_type","complete_imported_example","axiom_audit"].every(k=>eq(a[k],b[k])));ck("public example source slice "+a.name,cur.subject.full_driver_utf8.slice(a.driver_start_utf16,a.driver_end_utf16)===a.complete_imported_example);ck("public current source extent "+a.name,a.source_start_utf16===v.source_start_utf16&&a.source_end_utf16===v.source_end_utf16);ck("public source identity "+a.name,eq(a.source,cur.subject.source));}
 ck("type packet equals API",eq(d.types.types,cur.public_types));
 const audits=raw=>[...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
 ck("source audit order literal",eq(audits(src),audits(old.subject.full_source_utf8)));
 ck("driver/source/API audit order",eq(audits(src),audits(cur.subject.full_driver_utf8))&&eq(audits(src),cur.ordered_axiom_audits));
 const providers=d.providers.providers;
 for(const n of d.closure.nodes){
   ck("closure whole source identity "+n.module,eq(H.textPin(n.full_source_utf8),n.source));
   const own=n.module===cur.subject.module;const p=n.qualification?.path;
   if(own){ck("closure own source exact",eq(n.source,cur.subject.source)&&n.full_source_utf8===src);ck("own remains uncompiled",n.object===null&&n.qualification===null);continue;}
   if(p){const i=providers.findIndex(r=>r.module===n.module),r=providers[i];ck("exact nonnegative provider locator "+n.module,i>=0&&p[0]==="providers"&&p[1]===i);ck("current provider authority "+n.module,eq(n.qualification.authority,d.authority));ck("retained full qualification row "+n.module,eq(n.qualification.complete_original_scope,r));ck("provider source/object "+n.module,eq(n.source,r.source)&&eq(n.object,r.object));}
   else{const z=d.pending[n.module];ck("pending exact source "+n.module,!!z&&eq(z.source,n.source));ck("pending exact API/peer "+n.module,!!z&&eq(n.qualification.API,z.API)&&eq(n.qualification.source_peer,z.peer||z.source_peer));ck("pending no object "+n.module,n.object===null);}
 }
 ck("closure project order retained",eq(d.closure.topological_order,d.oldClosure.topological_order));
 ck("closure project edges retained",eq(d.closure.edges,d.oldClosure.edges));
 for(const c of d.contracts.contracts){const w=d.contracts.whole_sources.find(w=>w.module===c.module);ck("contract whole owner "+c.qualified_name,!!w&&eq(w.source,c.source));if(!w)continue;ck("contract complete declaration slice "+c.qualified_name,w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck("contract full header prefix "+c.qualified_name,c.full_declaration.startsWith(c.full_header));ck("contract identities "+c.qualified_name,eq(H.textPin(c.full_header),c.header_identity)&&eq(H.textPin(c.full_declaration),c.declaration_identity));const n=d.closure.nodes.find(n=>n.module===c.module);ck("contract current owner join "+c.qualified_name,!!n&&eq(n.source,c.source));}
 for(const c of d.SDK.contracts){const w=d.SDK.whole_sources.find(w=>w.module===c.module);ck("SDK whole owner "+c.qualified_name,!!w&&eq(w.source,c.source));if(!w)continue;ck("SDK complete source slice "+c.qualified_name,w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck("SDK full header prefix "+c.qualified_name,c.full_declaration.startsWith(c.full_header));ck("SDK header/declaration hashes "+c.qualified_name,eq(H.textPin(c.full_header),c.header_identity)&&eq(H.textPin(c.full_declaration),c.declaration_identity));}
 ck("exact Nat.lt_irrefl standard contract",d.SDK.contracts.some(c=>c.qualified_name==="Nat.lt_irrefl"&&c.full_header.includes("Not (LT.lt n n)")));
 if(d.tag!=="PRIMITIVE")ck("exact ite_true standard contract",d.SDK.contracts.some(c=>c.qualified_name==="ite_true"&&c.full_header.includes("if True then a else b")));
 const rows=d.reuse.rows||[];for(const r of rows){const w=d.reuse.whole_donor_sources.find(w=>w.module===r.donor_module),q=ex(w.full_source_utf8,r.name),a=ex(src,r.name);ck("literal donor source "+r.name,eq(w.source,r.donor_source));ck("complete donor extent "+r.name,eq(q,r.donor_complete_declaration));ck("current copied declaration "+r.name,a.full_declaration===r.own_complete_declaration.full_declaration);ck("copied proof body literal "+r.name,r.whole_declaration_literal?q.full_declaration===a.full_declaration:q.full_declaration.slice(q.full_header.length)===a.full_declaration.slice(a.full_header.length));ck("no imported private name "+r.name,r.imported===false);}
 for(const r of d.reuse.records||[]){const w=d.reuse.whole_sources.find(w=>w.module===r.donor_module),v=ex(w.full_source_utf8,r.name),a=ex(src,r.name);ck("current donor full source "+r.name,eq(w.source,r.donor_source));ck("current donor source slice "+r.name,eq(v,r.donor_extent));ck("current own copied extent "+r.name,eq(a,r.current_extent));ck("current literal donor "+r.name,v.full_declaration===a.full_declaration);ck("no private import "+r.name,r.imported_private_name===false);}
 ck("all source/public counts fixed",cur.counts.declarations===old.counts.declarations&&cur.counts.full_public_types===old.counts.full_public_types&&cur.counts.axiom_audits===old.counts.axiom_audits);
 ck("current source bytes",cur.counts.source_bytes===H.textPin(src).bytes);
 ck("source freshness",cur.subject.source.git_blob!==old.subject.source.git_blob);
 ck("no admits or proof disabling",!/^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|native_decide)\b/m.test(src));
 return{schema:"P196_NATIVE24_NARROW_REPAIR_STATIC_CHECKS_V1",scope:"Pure source/API/metadata comparisons only. No Lean elaboration, compiler, native, or endpoint call.",subject:{source:cur.subject.source,driver:cur.subject.driver},comparisons:records.length,findings:records.filter(r=>!r.pass),records};
}
function reviewNineSigns(d,A,parentPeer,join,actualProviders,actualCurrent,H){
 const a=runRepairChecks(d,H),checks=a.records.map(x=>({label:x.topic,matched:x.pass})),base=checks.length,ck=(label,v)=>checks.push({label:"ROOT "+label,matched:!!v}),eq=(n,x,y)=>ck(n,H.equal(x,y));
 const S=d.source.raw,D=A.subject.full_driver_utf8;
 eq("whole current source",H.textPin(S),A.subject.source);eq("source literal in final API",A.subject.full_source_utf8,S);eq("whole driver",H.textPin(D),A.subject.driver);
 const expected={...d.API,static_checks:A.static_checks};eq("only final static-reference closure",A,expected);
 eq("complete source and type counts",[A.counts.declarations,A.counts.private_declarations,A.counts.public_declarations,A.counts.full_public_types,A.counts.axiom_audits,A.counts.structures,A.counts.structure_fields],[27,24,3,3,3,0,0]);
 eq("exact source/driver bytes",[A.counts.source_bytes,A.counts.driver_bytes],[27108,1868]);
 eq("public statement order",A.public_types.map(x=>x.name),["nine_preserving_prefix_order","nine_preserving_port_defect_sign","returned_singleton_nine_two_signs"]);
 for(const x of A.public_types){ck("complete source type "+x.name,S.includes(x.complete_source_type));ck("complete imported type "+x.name,D.includes(x.complete_imported_example));}
 eq("corrected only three helper declarations",d.inverse.changed_declarations.slice().sort(),["cycleDynamics","edge_terminal_zero","nine_phase_two_signs"].sort());
 eq("exact preventive source regions",d.inverse.regions.length,3);
 ck("cycle final guard",S.includes("dif_neg (Nat.lt_irrefl t)"));ck("official terminal ite_true",S.includes("if_pos rfl, ite_true, Option.toList, List.length_nil"));
 eq("source not previously consumed",actualCurrent.excluded_source_ids.includes(A.subject.source.git_blob),false);eq("actual ledger size",actualCurrent.count,1084);
 eq("retained actual163 rows",actualProviders.providers.slice(0,163),d.providers.providers);eq("actual164 size",actualProviders.providers.length,164);
 let qualified=0,pending=0;for(const n of d.closure.nodes){if(n.module===A.subject.module)continue;if(n.object!==null){qualified++;const p=actualProviders.providers.find(x=>x.module===n.module);eq("actual supplier row "+n.module,n.qualification.complete_original_scope,p);}else{pending++;eq("one pending module",n.module,"P196.OriginalMotifNineRightDefect");eq("pending source with closed peer",n.source,parentPeer.source);eq("pending API with closed peer",n.qualification.API,parentPeer.API);}}
 eq("closure qualified and pending",[qualified,pending],[38,1]);eq("parent peer closed status",parentPeer.status,"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE");eq("parent peer findings",parentPeer.findings,[]);eq("parent exact two statements",parentPeer.public_types.length,2);
 eq("additive current-parent join findings",join.findings,[]);eq("all parent join checks pass",(join.checks??[]).every(x=>x.matched??x.pass??x.ok),true);
 ck("original complete-edge inputs",S.includes("(e : MotifEdge a b) (hInput : a.motif = [9])")&&S.includes("(hOutput : e.outMotif = [9]) (hLeft : e.outLeft = b.left)"));
 ck("growth delay retained",S.includes("10 ^ xs.length * portDelay t")&&S.includes("portDelay (initial e.overflow) = 1")&&S.includes("else 9 * s.low"));
 ck("true suffix and terminal retained",S.includes("path_terminal_high e.suffix a.center e.terminal"));
 ck("sign is exact equivalence",S.includes("(e.port.low = 0 ↔ 0 < centralDefect a) ∧")&&S.includes("(e.port.low = 1 ↔ centralDefect a < 0)"));
 ck("return positive and complete",S.includes("(p : Nat) (hp : 0 < p) (f : Nat → Frame)")&&S.includes("(e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))")&&S.includes("(hReturn : f p = f 0) (hInitial : (f 0).motif = [9])"));
 ck("growth from admitted frequency",S.includes("motif_phase_terminal_frequency C i t ht hphase"));
 ck("actual left alignment derived",S.includes("returning_cycle_rigid_left t f e hreturn j hj")&&S.includes("rw [hgain, hr.2.1] at h"));
 ck("actual sign witnesses retained",S.includes("(e j hj).port.low = 0 ∧ 0 < centralDefect (f j)")&&S.includes("(e j hj).port.low = 1 ∧ centralDefect (f j) < 0"));
 ck("no free exterior or schedule axiom",!/^\s*(axiom|opaque|unsafe|partial)\b|\b(sorry|admit|native_decide)\b/m.test(S));
 eq("author compiler calls",A.source_compiler_invocations,0);eq("author imported driver calls",A.imported_driver_invocations,0);eq("author native calls",A.native_invocations,0);
 const findings=checks.filter(x=>!x.matched);return{schema:"P196_NINE_RETURN_SIGNS_ROOT_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE",comparisons:checks.length,independent_root_checks:checks.length-base,findings,checks,native_invocations:0};
}