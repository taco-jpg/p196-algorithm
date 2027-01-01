function checkExcludedPeer(I,M){
 const {H,P}=Function(I.HELPERS)(),checks=[],byPin={};
 const eq=(key,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b),r={key,pass};if(!pass){const small=v=>typeof v==="string"&&v.length>400?{identity:H.ident(v),head:v.slice(0,120)}:v;r.actual=small(a);r.expected=small(b);}checks.push(r);},ok=(k,v)=>eq(k,!!v,true),clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd(),norm=s=>s.replace(/\s+/g," ").trim();
 for(const[k,id]of Object.entries(M.roles)){eq("input."+k,H.ident(I[k]),id);byPin[id.git_blob]=I[k];}eq("inputs.count",Object.keys(I).length,M.input_count);
 const A=JSON.parse(I.API),PA=JSON.parse(I.PARENT_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),all=[...A.declarations,...A.used_contracts],E=M.expected,parsed={};
 eq("api.counts",[A.declarations.length,A.used_contracts.length,all.length],[E.counts.own,E.counts.imported,E.counts.total]);eq("api.unique",new Set(all.map(d=>d.owner+"."+d.qualified)).size,E.counts.total);
 for(const d of all){ok("owner.present."+d.qualified,typeof byPin[d.owner]==="string");const q=P.apiDecl(byPin[d.owner],d.name,d.owner,d.kind);q.body=clean(q.body);q.declaration=clean(q.declaration);parsed[d.owner+"."+d.name]=q;for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("contract."+d.qualified+"."+k,q[k],d[k]);}
 const own=A.declarations,end=own.at(-1),parent=A.original17_parent,pred=own.find(d=>d.name===E.predicate),core=own.find(d=>d.name===E.core),data=own.find(d=>d.name===E.new_data),oldData=PA.declarations.find(d=>d.name===E.parent_data);
 eq("namespace.source",[...I.SOURCE.matchAll(/^namespace\s+([^\n]+)$/gm)].map(x=>x[1]),[E.namespace]);eq("namespace.end",[...I.SOURCE.matchAll(/^end\s+([^\n]+)$/gm)].map(x=>x[1]),[E.namespace]);
 eq("original17.args",end.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);eq("original17.binders",end.binders,parent.binders);eq("original17.parent",parsed[parent.owner+"."+parent.name],parent);eq("original17.full_parent_first",norm(end.type),norm("("+parent.type+") ∧ "+data.name+" L W P a r u v q h p g b"));
 eq("local.complete_conclusion",norm(pred.body),norm("KappaZeroCountOneEightAThirteenAt L W P a r u v q h p g s ∧ GrowingCoupledNineAt W P q h p g (s - 5) ∧ GrowingCoupledNineAt W P q h p g (s - 4) ∧ q (s - 3) = 17"));
 eq("copy.count",A.copied_private.length,5);for(const d of A.copied_private){eq("copy.donor."+d.name,parsed[d.owner+"."+d.name].declaration,d.declaration);eq("copy.selected."+d.name,own.find(q=>q.name===d.name).declaration,d.declaration);}
 eq("inverse.before_empty",V.before,H.ident(""));eq("inverse.after",V.after,M.roles.SOURCE);eq("inverse.forward",[V.forward.offset,V.forward.delete,V.forward.insert],[0,"",I.SOURCE]);eq("inverse.reverse",[V.inverse.offset,V.inverse.delete,V.inverse.insert],[0,I.SOURCE,""]);eq("inverse.no_existing_source_edit",V.existing_sources_modified,0);eq("inverse.no_verified_tree_mutation",V.verified_tree_mutations,0);eq("inverse.adapter_site_count",V.literal_adapter_sites,6);
 const pairs=[[oldData.declaration,data.declaration],[parent.header,end.header],[parent.body,end.body]];eq("adapter.count",V.adapters.length,3);for(let i=0;i<pairs.length;i++){const [a,b]=pairs[i],ad=V.adapters[i];eq("adapter.before_identity."+i,H.ident(a),ad.before);eq("adapter.after_identity."+i,H.ident(b),ad.after);let f=a;for(const[j,s]of ad.spans.entries()){eq("adapter.unique_forward."+i+"."+j,f.split(s.before).length,2);f=f.replace(s.before,()=>s.after);}eq("adapter.forward."+i,f,b);let r=b;for(const[j,s]of [...ad.spans].reverse().entries()){eq("adapter.unique_reverse."+i+"."+j,r.split(s.after).length,2);r=r.replace(s.after,()=>s.before);}eq("adapter.reverse."+i,r,a);}
 eq("generator.public",G.public_prefix+G.public_examples.map((x,i)=>x.text+"\n\n"+G.public_suffix_queries[i]).join("\n\n")+"\n",I.PUBLIC);eq("generator.full",G.full_prefix+I.PARENT_FULL+G.full_suffix,I.FULL);
 const pb=P.assertionBlocks(I.PARENT_FULL),fb=P.assertionBlocks(I.FULL),ob=P.assertionBlocks(I.PUBLIC),pub=own.filter(d=>!/^private\b/.test(d.header));eq("audit.parent_count",pb.length,E.counts.parent_assertions);eq("audit.own_count",ob.length,5);for(let i=0;i<pb.length;i++)eq("audit.retained."+i,fb[i],pb[i]);
 for(let i=0;i<pub.length;i++){const d=pub[i],ex=P.publicExample(d);eq("audit.public."+d.name,ob[i],ex);eq("audit.full."+d.name,fb[pb.length+i],ex);eq("audit.query."+d.name,G.public_suffix_queries[i],"#print axioms "+d.qualified);for(const role of ["PUBLIC","FULL"]){const at=I[role].lastIndexOf(ex);ok("audit.own_namespace."+role+"."+d.name,at>=0&&I[role].slice(0,at).split("\n").includes("open "+E.namespace));}}
 for(const role of ["SOURCE","PUBLIC","FULL"]){const t=P.scanLean(I[role]);eq(role+".mask_length",t.length,I[role].length);ok(role+".no_admission",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(t));ok(role+".autoImplicit_false",/^set_option autoImplicit false$/m.test(t));}
 function assign(t){let p=0,b=0,c=0;const m=P.scanLean(t);for(let i=0;i<m.length-1;i++){const x=m[i];if(x==="(")p++;else if(x===")")p--;else if(x==="[")b++;else if(x==="]")b--;else if(x==="{")c++;else if(x==="}")c--;else if(x===":"&&m[i+1]==="="&&p===0&&b===0&&c===0)return i;}throw Error("Missing top-level assignment");}
 function counts(t){const rows=P.assertionBlocks(t).map(x=>{const at=assign(x),h=x.slice(7,at).trim(),ci=P.topColon(h);return{binders:h.slice(0,ci).trim(),type:h.slice(ci+1).trim(),proof:x.slice(at+2).trim().replace(/^by\s*/,"")};}),terminal=rows.filter(x=>/^exact\s+(?:Iff\.)?rfl$/.test(x.proof)).length,recursive=rows.filter(x=>/^funext\s/.test(x.proof)&&/cases[\s\S]*<;>\s*rfl$/.test(x.proof)).length,constructor=rows.filter(x=>/^constructor\b/.test(x.proof)&&x.type.startsWith("Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits ")).length;return{assertions:rows.length,arguments:rows.reduce((n,x)=>n+P.binderArgs(x.binders).length,0),terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};}

 const pc=counts(I.PUBLIC),fc=counts(I.FULL);eq("audit.public_counts",[pc.assertions,pc.arguments,pc.complete_bodies],E.counts.public);eq("audit.full_counts",[fc.assertions,fc.arguments,fc.complete_bodies],E.counts.full);eq("audit.body_partition",[fc.terminal,fc.recursive,fc.constructor],E.counts.partition);
 const carry=A.primitive_carry;eq("carry.source_span",byPin[carry.source.git_blob].slice(carry.offset_utf16,carry.end_utf16),carry.body);eq("carry.identity",H.ident(carry.body),carry.identity);

 const producer=own.find(d=>d.name==="actual_count_one_eight_previous_ports");
 const anchors=[
 ["same growing A",producer.body,"actual_growing_cell L a (s - 5) aa endA"],
 ["genuine preceding A quotients",producer.body,"folded_carry_transition a L (s - 6)"],
 ["same preceding R cell",producer.body,"actual_ng_cell W r (s - 5) ar endR"],
 ["joint A9 andR9",producer.body,"a (s - 6) = 9 ∧ carry a (s - 6) = 0"],
 ["U18 actual",producer.body,"u (s - 5) = 18"],
 ["V coefficient correlated",producer.body,"v (s - 5) = 16 + carry u (s - 5)"],
 ["Q coefficient correlated",producer.body,"q (s - 5) = 13 + 2 * carry u (s - 5) + carry v (s - 5)"],
 ["same producer consumed",core.body,"actual_count_one_eight_previous_ports"],
 ["same whole retainedflat",core.body,"have flat := earlier.1.1.1"],
 ["actual Q10",core.body,"have qTen := earlier.1.2 qEight"],
 ["actual inner reflected Q0",core.body,"carry q (W - (s - 3)) = 0"],
 ["true Q growing cell",core.body,"actual_growing_cell W q (s - 4) aq endQ"],
 ["true preceding Q quotient",core.body,"folded_carry_transition q W (s - 5)"],
 ["shifted outer reflectedcut supplied",core.body,"carry q (W - (s - 5)) = 1"],
 ["shared H equation",core.body,"h (s - 4) + 8 = q (s - 5)"],
 ["H range",core.body,"5 ≤ h (s - 4) ∧ h (s - 4) ≤ 8"],
 ["current band type comesfromflat",core.body,"⟨hNine, pNine, currentBand, hLow, hInner, pLow, pInner⟩"],
 ["actual H currentcell",core.body,"actual_ng_cell P h (s - 3) ah endH"],
 ["actual P currentcell",core.body,"actual_ng_cell P p (s - 3) ap endP"],
 ["middle G originalprojection",core.body,"g (s - 4) = 9 := middleNine.1.1.1"],
 ["actual H middlecell",core.body,"actual_ng_cell P h (s - 4) ah endH"],
 ["actual P middlecell",core.body,"actual_ng_cell P p (s - 4) ap endP"],
 ["same P upper9",core.body,"p (s - 4) ≤ 9"],
 ["same P lower11",core.body,"11 ≤ p (s - 4)"],
 ["first originalbefore",end.body,"before (i - 6) (by omega)"],
 ["second originalbefore",end.body,"before (i - 5) (by omega)"],
 ["first subtractionidentity",end.body,"3 + (i - 6) = i + 2 * count - 5"],
 ["second subtractionidentity",end.body,"3 + (i - 5) = i + 2 * count - 4"],
 ["same count andwalk",end.body,"supplied.2 count positive bounded walk eighteen"],
 ["same fiveguards",end.body,"profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero"],
 ["same actual originalsystem",end.body,"have system := old.1.1.1"],
 ["same actual room",end.body,"have lastA := incoming.1.1.2.2.1"],
 ["Q8 contradiction applied",end.body,"system (by omega) room exactEntry.2 eightMode.1 middleNine"],
 ["Q17 retained",end.body,"exact seventeenMode.1"]];
 for(const[k,t,x]of anchors)ok("math.source."+k,t.includes(x));
 const pe=V.partial_extension;eq("partial.source",H.ident(I.PARTIAL_SOURCE),A.partial_source);eq("partial.before",pe.before,A.partial_source);eq("partial.after",pe.after,M.roles.SOURCE);eq("partial.two_spans",pe.spans.length,2);
 let pf=I.PARTIAL_SOURCE;for(const[i,s]of pe.spans.entries()){eq("partial.forward_unique."+i,pf.split(s.before).length,2);pf=pf.replace(s.before,()=>s.after);}eq("partial.forward_exact",pf,I.SOURCE);
 let pr=I.SOURCE;for(const[i,s]of [...pe.spans].reverse().entries()){eq("partial.reverse_unique."+i,pr.split(s.after).length,2);pr=pr.replace(s.after,()=>s.before);}eq("partial.reverse_exact",pr,I.PARTIAL_SOURCE);
 eq("partial.seven_declarations",A.retained_partial_declarations.length,7);
 for(const d of A.retained_partial_declarations){const q=P.apiDecl(I.PARTIAL_SOURCE,d.name,A.partial_source.git_blob,d.kind);q.body=clean(q.body);q.declaration=clean(q.declaration);for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("partial.contract."+d.name+"."+k,q[k],d[k]);eq("partial.literal_selected."+d.name,own.find(x=>x.name===d.name).declaration,d.declaration);}
 const ar=JSON.parse(I.AUTHOR_REPORT),rep=JSON.parse(I.AUTHOR_REPRO),math=JSON.parse(I.ROOT_MATH),peer=JSON.parse(I.PARENT_PEER_DECISION);
 eq("author.selected_counts",[ar.passed,ar.total,ar.failures.length],[4269,4269,0]);eq("author.saved_reproduction",[rep.passed,rep.total,rep.byte_exact],[4269,4269,true]);eq("math.source",math.source,M.roles.SOURCE);eq("math.author",math.author,"390");eq("math.reviewer",math.reviewer,"Root");eq("parent.peer_source",peer.source,M.roles.PARENT_SOURCE);
 ok("parent.additive_peer_join",I.PARENT_PEER_JOIN.includes("57af608bd86452f8be6c7670d6396e74e6fd1a9e"));
 for(const k of ["native","lean","host","provider","ref","enumeration"])eq("execution."+k,A.execution[k],0);
 return{schema:"p196-count-one-q8-root-independent-source-report-v1",status:"SOURCE_ONLY_UNCOMPILED",source:M.roles.SOURCE,reviewer:"Root",author:"390",total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),contracts:{own:11,imported:225,total:236,owners:new Set(all.map(d=>d.owner)).size},input_count:M.input_count,counts:{public:pc,full:fc},mathematical_review:M.roles.ROOT_MATH,source_anchors:anchors.length,author_reproduction:M.roles.AUTHOR_REPRO,parent_peer:M.roles.PARENT_PEER_DECISION,checks,qualification:"Independent mathematical source/API/attachment review. Conditional count-one Q8 exclusion only; no compiler, kernel, emitted-axiom, count-two/other-guard or P196 conclusion.",execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}