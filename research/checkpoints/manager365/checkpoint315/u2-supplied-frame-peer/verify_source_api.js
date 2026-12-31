"use strict";
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
return function review(input,H){
 const checks=[]; const c=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const compact=s=>P.mask(s).replace(/\s+/g,"");
 const clean=d=>{const s=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration:s,body:s.slice(P.top(s,":=")+2).trim()};};
 const whole=(x,label)=>{c("whole identity "+label,eq(H.ident(x.body),x.identity));};
 whole(input.author_complete,"author complete"); whole(input.author_receipt,"author receipt"); whole(input.coexisting_owner,"coexisting OuterAncestry");
 const C=JSON.parse(input.author_complete.body),R=JSON.parse(input.author_receipt.body);
 c("author complete exact selected",input.author_complete.identity.git_blob==="bff5aa27d32bf8c251e106018c1322fb7ca74cc7");
 c("author schema members14",Array.isArray(C.members)&&C.members.length===14&&C.member_count===14);
 const members=new Map(C.members.map(x=>[x.path,x]));
 c("author paths unique",members.size===C.members.length);
 for(const m of C.members)whole(m,m.path);
 c("author receipt binds same complete",eq(R.complete,input.author_complete.identity)&&R.member_count===14);
 c("receipt has every original member",C.members.every(m=>R.members.some(x=>x.path===m.path&&x.hashes_match&&x.published_sha_matches&&x.whole_read_sha_matches)));
 const get=p=>members.get(p);
 const D=JSON.parse(get("checks/INPUTS.json").body),A=JSON.parse(get("FULL_API.json").body),I=JSON.parse(get("SOURCE_INVERSE.json").body);
 const O=JSON.parse(get("SOURCE_OWNER_MAP.json").body),M=JSON.parse(get("SAME_FRAME_PREMISE_MAP.json").body),T=JSON.parse(get("history/AUTHOR_COMPUTED_DRAFTS_AND_CORRECTIONS.json").body);
 const S=get("sources/P196/Actual196TwoFourteenSuppliedSixColumns.lean"),s=S.body,ds=P.scan(s).map(clean),pub=ds.filter(d=>!d.private),root=pub[0];
 c("source exact pin",S.identity.git_blob==="464bf8db5c4b743d6dd688579e7038ba30fd6019");
 c("complete selected source equality",eq(C.selected_source,S.identity)&&eq(A.source,S.identity)&&eq(D.source.identity,S.identity)&&D.source.body===S.body);
 c("source public1 private12",pub.length===1&&ds.length===13);
 c("sole correct import",eq([...P.mask(s).matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196.Actual196TwoFourteenOuterDescent"]));
 c("source strict options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 c("no proof escape",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(P.mask(s)));
 c("no reserved prefix label",!/\b(?:have|let|def|theorem)\s+prefix\b|\(prefix\s*:/.test(P.mask(s)));
 c("no named opaque decide",!/:\s*[A-Z]\w*\s*:=\s*by\s+decide/.test(P.mask(s)));
 c("no trailing unguarded ground rw decide",!/rw\s*\[[^\]]*\]\s*\n\s*(?:decide|rfl)/.test(P.mask(s)));
 c("source only public query",eq([...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),["seven_step_six_columns_refinement"]));
 c("source API full declaration coverage",eq(ds.map(d=>d.name),A.source_declarations.map(d=>d.name)));
 for(const d of ds){
   const a=A.source_declarations.find(a=>a.name===d.name);
   c("API complete header "+d.name,d.header===a.header);
   c("API complete declaration "+d.name,d.declaration===a.declaration);
   c("API all binders "+d.name,eq(d.args,a.args)&&d.binders===a.binders&&d.arity===a.arity);
   c("API complete type and body "+d.name,d.type===a.type&&d.body===a.body);
 }
 const frameArgs=["t","L","d","e1","e2","e3","e4","e5","e6","e7","J1","J2","J3","J4","J5","J6","J7","p","z","r","n0","n4","a","b","c","n7"];
 const allArgs=[...frameArgs,"history","rowPrefix"];
 c("public all28 exact arguments",eq(root.args,allArgs)&&root.arity===28);
 c("premise map all28 equality",eq(M.input_arguments,allArgs)&&M.frame_arity===26);
 const ownerBy=new Map(D.owners.map(o=>[o.identity.git_blob,o]));
 for(const o of D.owners)whole(o,"owner "+o.key);
 ownerBy.set(input.coexisting_owner.identity.git_blob,input.coexisting_owner);
 function namespaceAt(text,pos){
   const stack=[];for(const line of P.mask(text.slice(0,pos)).split("\n")){
     let m=/^namespace\s+([A-Za-z0-9_.]+)\s*$/.exec(line);
     if(m){stack.push({kind:"namespace",name:m[1]});continue;}
     if(/^section(?:\s+[A-Za-z0-9_]+)?\s*$/.test(line)){stack.push({kind:"section",name:""});continue;}
     if(/^end(?:\s+[A-Za-z0-9_.]+)?\s*$/.test(line))stack.pop();
   }
   return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
 }
 const imported=A.imported_declarations;
 c("imported exact20 owners",imported.length===20);
 for(const a of imported){
   const o=ownerBy.get(a.owner.git_blob);
   c("imported whole owner join "+a.qualified,!!o&&eq(o.identity,a.owner));
   c("imported complete literal declaration "+a.qualified,!!o&&o.body.slice(a.offset,a.offset+a.declaration.length)===a.declaration);
   c("imported exact owning namespace "+a.qualified,!!o&&namespaceAt(o.body,a.offset)===a.namespace);
   const om=O.imported_owner_spans.find(x=>x.qualified===a.qualified);
   c("owner map exact full span "+a.qualified,!!om&&eq(om.owner,a.owner)&&om.offset===a.offset&&om.declaration===a.declaration);
 }
 const frame=imported.find(x=>x.name==="SevenStepFrame"),prev=imported.find(x=>x.name==="PreviousColumnRow");
 c("frame26 exact parameter join",eq(frame.args,frameArgs)&&frame.arity===26);
 const fcall="SevenStepFrame "+frameArgs.join(" ");
 c("complete frame is identical first conclusion",compact(root.type).startsWith(compact(fcall+" ∧")));
 c("supplied frame identical input",compact(root.binders).includes(compact("(history : "+fcall+")")));
 c("whole retained proof no replacement",root.body.includes("have retained := history")&&root.body.includes("exact ⟨retained,rowPrefix,strongerRoom"));
 c("no new existential choice",!/(?:\bchoose\b|\bClassical\.choose\b|\bexistsi\b)/.test(P.mask(root.body)));
 c("previous row full canonical map and mode",compact(prev.body)===compact("Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧ (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧ DecimalDigits.carry (columnSum e K) K = mode"));
 c("full frame old room",frame.body.includes("8 ≤ L"));
 c("first three exact width equalities",frame.body.includes("J1 = L")&&frame.body.includes("J2+1 = J1")&&frame.body.includes("J3 = J2"));
 c("original source rooms at least7",frame.body.includes("7 ≤ J2")&&frame.body.includes("7 ≤ J3"));
 c("all seven same predecessors retained",["PreviousColumnRow t L d e1 J1 0","PreviousColumnRow (t-1) J1 e1 e2 J2 1","PreviousColumnRow (t-2) J2 e2 e3 J3 0","PreviousColumnRow (t-3) J3 e3 e4 J4 1","PreviousColumnRow (t-4) J4 e4 e5 J5 0","PreviousColumnRow (t-5) J5 e5 e6 J6 0","PreviousColumnRow (t-6) J6 e6 e7 J7 1"].every(x=>frame.body.includes(x)));
 c("later parameters remain in complete frame",["p z r n4","J7 a b c n7","ThreeTenPlusGrowingCases"].every(x=>frame.body.includes(x)));
 const rows548=ownerBy.get("548575a4c343217174f34d8cf4f109daeffe7618"),ancestry=input.coexisting_owner;
 c("548575 imports coexisting051930 module",rows548.body.startsWith("import P196.Actual196TwoFourteenOuterAncestry\n"));
 c("middle imports FirstRows",ownerBy.get("857e5ee638bda6634454cb8276769d4abd508307").body.startsWith("import P196.Actual196TwoFourteenOuterFirstRows\n"));
 c("051930 is distinct body",ancestry.identity.git_blob==="0519302b2e3985227d3747e9f570c7680c7b1a7d"&&ancestry.body!==rows548.body);
 const publicA=P.scan(rows548.body).filter(x=>!x.private).map(x=>x.qualified),publicB=P.scan(ancestry.body).filter(x=>!x.private).map(x=>x.qualified);
 c("coexisting public declarations disjoint",publicA.every(x=>!publicB.includes(x)));
 c("owner map labels distinct modules",O.supporting_sources.some(x=>x.module==="P196.Actual196TwoFourteenOuterFirstRows"&&x.source.git_blob===rows548.identity.git_blob)&&O.supporting_sources.some(x=>x.module==="P196.Actual196TwoFourteenOuterAncestry"&&x.source.git_blob===ancestry.identity.git_blob));
 function blocks(text){
   const starts=[...P.mask(text).matchAll(/^example\b/gm)].map(m=>m.index);
   return starts.map((at,i)=>{
     let b=text.slice(at,starts[i+1]??text.length);
     const stop=/\n(?:#print\b|open\b|set_option\b|namespace\b|end\b|import\b)/.exec(P.mask(b));if(stop)b=b.slice(0,stop.index);
     b=b.trim();const markers=[...P.mask(b).matchAll(/:=\s*by\b/g)];if(!markers.length)throw Error("missing audit proof");
     const k=markers[markers.length-1].index,h=b.slice("example".length,k).trim(),col=P.top(h,":");
     const binders=h.slice(0,col).trim(),type=h.slice(col+1).trim(),proof=b.slice(k+2).trim();
     return {body:b,binders,args:P.args(binders),type,proof,offset:at};
   });
 }
 function assertions(a){return {blocks:blocks(a.body),queries:[...a.body.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1])};}
 const pubAudit=get("audits/FullPublic1_28.lean"),impAudit=get("audits/FullImported20_89_14Bodies.lean"),fullAudit=get("audits/FullCombined21_117_14Bodies.lean");
 const pa=assertions(pubAudit),ia=assertions(impAudit),fa=assertions(fullAudit),all=[root,...imported];
 c("public audit1/28",pa.blocks.length===1&&pa.blocks[0].args.length===28);
 c("imported audit20/89",ia.blocks.length===20&&ia.blocks.reduce((n,b)=>n+b.args.length,0)===89);
 c("combined audit21/117",fa.blocks.length===21&&fa.blocks.reduce((n,b)=>n+b.args.length,0)===117);
 c("combined all21 exact axiom queries",eq(fa.queries,all.map(d=>d.qualified)));
 c("public exact axiom query",eq(pa.queries,[root.qualified]));
 c("imported exact20 queries",eq(ia.queries,imported.map(d=>d.qualified)));
 c("combined assertions literal composition",eq(fa.blocks.map(b=>b.body),[...pa.blocks,...ia.blocks].map(b=>b.body)));
 c("14 complete definition body examples",imported.filter(d=>d.kind==="def").length===14&&fa.blocks.filter(b=>/^(?:by\s+exact (?:Iff\.rfl|rfl)|by\s+funext)/.test(b.proof)).length===14);
 for(let n=0;n<all.length;n++){
   const d=all[n],a=fa.blocks[n],call=d.qualified+" "+d.args.join(" ");
   c("full audit all binders "+d.qualified,compact(a.binders)===compact(d.binders)&&eq(a.args,d.args));
   if(d.kind==="theorem"){
     c("full theorem result "+d.qualified,compact(a.type)===compact(d.type));
     c("direct theorem call "+d.qualified,compact(a.proof)===compact("by exact "+call));
   } else if(!d.recursive_equations){
     const op=d.type==="Prop"?"↔":"=";
     c("full definition body "+d.qualified,compact(a.type)===compact(call+" "+op+" ("+d.body+")"));
     c("definition reflexive proof "+d.qualified,compact(a.proof)===compact("by exact "+(op==="↔"?"Iff.rfl":"rfl")));
   } else {
     const body=d.name==="carry"?"(fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)":"(fun n => match n with | 0 => [] | n + 1 => q start :: SevenColumnProjection.segment q (start + 1) n)";
     c("recursive full defining equations "+d.qualified,compact(a.type)===compact(call+" = "+body));
     c("recursive direct proof "+d.qualified,compact(a.proof)===compact("by funext n cases n <;> rfl"));
   }
 }
 for(const [label,a] of [["public",pubAudit],["imported",impAudit],["combined",fullAudit]]){
   const before=a.body.slice(0,a.body.indexOf("example"));
   c("audit own import "+label,before.includes("import P196.Actual196TwoFourteenSuppliedSixColumns"));
   c("audit own namespace before contract "+label,before.includes("open Actual196TwoFourteenSuppliedSixColumns"));
   c("audit full owner namespace "+label,before.includes("open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent"));
   c("audit explicit FiveTwelve owner "+label,before.includes("open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)"));
   c("audit wordPrefix owner open "+label,before.includes("SevenColumnProjection"));
   c("audit strict options "+label,before.includes("set_option autoImplicit false")&&before.includes("set_option Elab.async false"));
   c("audit no opaque decide/escape "+label,!/\b(sorry|admit|native_decide|decide)\b/.test(P.mask(a.body)));
 }
 c("addition inverse full source",I.operation.kind==="add_file"&&I.operation.before===null&&I.operation.after===s&&eq(I.operation.identity,S.identity));
 c("removal inverse exact same file",I.inverse.kind==="remove_exact_added_file"&&I.inverse.path===I.operation.path&&eq(I.inverse.required_identity,S.identity)&&I.inverse.restores===null);
 c("inverse complete public header/type",I.selected_public_header===root.header&&I.selected_public_type===root.type&&eq(I.selected_public_arguments,root.args));
 c("inverse both selected audits",eq(I.current_public_audit,pubAudit.identity)&&eq(I.current_combined_audit,fullAudit.identity));
 c("copied adapter count5",I.copied_private_adapters.length===5);
 for(const x of I.copied_private_adapters){
   const donor=ownerBy.get(x.donor.git_blob),recipient=ds.find(d=>d.name===x.name);
   c("literal donor adapter "+x.name,donor.body.slice(x.donor_offset,x.donor_offset+x.declaration.length)===x.declaration&&recipient.declaration===x.declaration);
   c("exact recipient adapter "+x.name,s.slice(x.recipient_offset,x.recipient_offset+x.declaration.length)===x.declaration&&eq(x.recipient,S.identity));
 }
 c("source history selected remains literal",eq(T.selected,S.identity)&&T.actual_native_failures.length===0);
 for(const draft of T.preserved_computed_drafts)whole(draft,"historical computed draft");
 c("two stored computed transitions",T.transitions.length===2);
 for(const tr of T.transitions){
   const from=T.preserved_computed_drafts.find(d=>eq(d.identity,tr.from)),to=eq(tr.to,S.identity)?S:T.preserved_computed_drafts.find(d=>eq(d.identity,tr.to));
   const ed=tr.edit;
   c("historical transition has exact endpoints "+tr.from.git_blob,!!from&&!!to&&!!ed);
 }
 const checksText=[
 ["frame9-field destructure","rcases history with ⟨_four,baseRoom,firstRow,secondRow,thirdRow,_fourth,_fifth,_sixth,_seventh⟩"],
 ["first row4-field destructure","rcases firstRow with ⟨step1,width1,head1,ports1⟩"],
 ["second row6-field destructure","rcases secondRow with ⟨step2,width2,_room2,ports2,head2,_center2⟩"],
 ["third row5-field destructure","rcases thirdRow with ⟨step3,width3,_room3,head3,ports3⟩"],
 ["first canonical admissibility","canonical_admissible _ _ _ step1.1"],
 ["second canonical admissibility","canonical_admissible _ _ _ step2.1"],
 ["third canonical admissibility","canonical_admissible _ _ _ step3.1"],
 ["first true ending0","have endX : carry X J1 = 0 := step1.2.2.2"],
 ["second true ending1","have endY : carry Y J2 = 1 := step2.2.2.2"],
 ["third true ending0","have endZ : carry Z J3 = 0 := step3.2.2.2"],
 ["X inlet exact pattern","rcases ports1 with ⟨_,_,_,xBack4,_,_,_,xLow4,_⟩"],
 ["Y inlet exact pattern","rcases ports2 with ⟨_,_,_,yBack3,nCut,_,_,_,yLow4,_,_⟩"],
 ["Z inlet exact pattern","rcases ports3 with ⟨_,_,_,zBack4,_,_,_,zLow4,_⟩"],
 ["n0 actual cut equality","change n0 = carry Y (J2 - 4) at nCut"],
 ["first map column4","rw [step1.2.2.1 4 (by omega)] at xc4"],
 ["first map column5","rw [step1.2.2.1 5 (by omega)] at xc5"],
 ["second map column4","rw [step2.2.2.1 4 (by omega)] at yc4"],
 ["second map column5","rw [step2.2.2.1 5 (by omega)] at yc5"],
 ["third map column4","rw [step3.2.2.1 4 (by omega)] at zc4"],
 ["third map column5","rw [step3.2.2.1 5 (by omega)] at zc5"],
 ["shared growing physical cell cuts","growing_fifth_sixth (Y 4) (Y 5) (carry Y 5) (carry Y (J2 - 4))\n      (carry Y (J2 - 5)) (carry Y 6) (carry Y (J2 - 6)) yc4 yc5"],
 ["n0 from actual cut transitivity","have nOne : n0 = 1 := nCut.trans yBack4"],
 ["input width proof original room","have room : 12 ≤ L := six_prefix_width d L baseRoom rowPrefix"],
 ["center source exact parity","have even := ay.2.2.2.2 5 (by omega) (by omega)"],
 ["Y width11 odd center","rw [y5] at even"],
 ["Y width12 exact cut identity","have sameCut : J2 - 6 = 6 := by omega"],
 ["Y width12 previous true zero","have backwardZero := yBack6"],
 ["Y width12 same-term rewrite","rw [sameCut] at backwardZero"]
 ];
 for(const [name,needle] of checksText)c(name,root.body.includes(needle));
 const ordered=["have xc4","have xc5","have yc4","have yc5","have nOne","have zc4","have zc5","have firstSix","have secondSix","have thirdSix","have room : 12","have strongerRoom"];
 c("all ports precede both strengthened rooms",ordered.every((x,n)=>root.body.indexOf(x)>=0&&(n===0||root.body.indexOf(ordered[n-1])<root.body.indexOf(x))));
 c("no early stronger floor use",!root.body.slice(0,root.body.indexOf("have room : 12")).includes("12 ≤ L")&&!root.body.slice(0,root.body.indexOf("have room : 12")).includes("14 ≤ L"));
 const output=root.type.split("∧").map(x=>x.trim());
 c("output20 complete conjuncts",output.length===20);
 c("all13 true cuts appended",output.slice(7).length===13&&output.slice(7).every(x=>x.startsWith("carry (columnSum e")));
 const proofReturn="exact ⟨retained,rowPrefix,strongerRoom,firstSix,secondSix,thirdSix,nOne,\n    xLow5,xBack5,xLow6,xBack6,yLow5,yBack4,yLow6,yBack5,yBack6,\n    zLow5,zBack5,zLow6,zBack6⟩";
 c("complete output exact reconstruction",root.body.endsWith(proofReturn));
 const widthD=ds.find(x=>x.name==="six_prefix_width");
 c("input symmetry L8 pair3/4",widthD.body.includes("columnSum_symmetric d 8 3")&&widthD.body.includes("columnSum d 8 3 = columnSum d 8 4"));
 c("input symmetry L9 pair3/5",widthD.body.includes("columnSum_symmetric d 9 3")&&widthD.body.includes("columnSum d 9 3 = columnSum d 9 5"));
 c("input symmetry L10 pair4/5",widthD.body.includes("columnSum_symmetric d 10 4")&&widthD.body.includes("columnSum d 10 4 = columnSum d 10 5"));
 c("input L11 true even center",widthD.body.includes("change (d 5 + d 5) % 2 = 0"));
 c("no stronger actual claim",!root.type.includes("False")&&!root.body.includes("Classical.choose")&&!root.binders.includes("110"));
 c("no Original9 wrapper in this packet",M.original9_wrapper_created===false);
 return {schema:"p196.seven-frame.independent-source-data.v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),counts:{public:[1,28],imported:[20,89,14],combined:[21,117,14],frame_parameters:26,conclusion_conjuncts:20,carry_equalities:13},scope:{source_api_only:true,lean_parse:0,native:0,provider_replay:0,host:0,enumeration:0,ref:0}};
};
