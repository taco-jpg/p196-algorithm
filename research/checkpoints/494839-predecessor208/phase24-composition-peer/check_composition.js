function checkProviderComposition(b){
 const c=[],add=(id,pass,evidence)=>c.push({id,pass:!!pass,evidence}),compact=s=>s.replace(/\s+/g,"");
 const all=[...b.api.own,...b.api.direct_called],get=n=>all.find(r=>r.name.endsWith("."+n));
 const bindings=r=>r.type.slice(r.type.indexOf("(width"),r.type.lastIndexOf(") :")+1);
 const p=get("caps_step23_to_provider_cover"),r24=get("caps_step23_fresh24"),oldp=get("caps_step23_to_cover"),c3=get("caps_code3_to_phase24_provider_cover"),c3final=get("caps_code3_fresh24"),c3old=get("caps_code3_to_phase24_cover"),entry=get("caps_step22_to_fresh23");
 for(const [label,a,z]of [["phase23",p,oldp],["phase23-code3",c3,c3old],["phase24",r24,p],["phase24-code3",c3final,c3]]){
  add("same-full-binders:"+label,compact(bindings(a))===compact(bindings(z)),{current:bindings(a),prior:bindings(z)});
 }
 add("same-fourway-call",compact(p.body).includes("caps_step23_to_coverwidthrowshcbhbhw15h27h36codehcodehremaininghsrc"),p.body);
 add("only-residual-removed",compact(p.body).includes("withhOne|hTwo|hFresh|hResidual")&&compact(p.body).includes("caps_residual24_compact_excludedwidthrowshcbhbhw15h27h36codehcodehremaininghResidual"),p.body);
 add("three-provider-order",compact(p.body).includes("exactOr.inlhOne")&&compact(p.body).includes("exactOr.inr(Or.inlhTwo)")&&compact(p.body).includes("exactOr.inr(Or.inrhFresh)"),p.body);
 add("two-earlier-alternatives-removed",compact(r24.body).includes("caps_earlier_providers24_excludedwidthrowshcbhbhw15h27h36(Or.inlhOne)")&&compact(r24.body).includes("caps_earlier_providers24_excludedwidthrowshcbhbhw15h27h36(Or.inrhTwo)"),r24.body);
 add("fresh24-branch-exact",compact(r24.body).endsWith("exacthFresh"),r24.body);
 for(const r of [c3,c3final]){
  add("same-code3-predecessor:"+r.name,compact(r.body).includes("caps_step22_to_fresh23widthrowshcbhbhw15h27h36codehcodehthreehsrc"),r.body);
  add("derived-code-half:"+r.name,compact(r.body).includes("codehcode(byomega)h23"),r.body);
 }
 add("Fresh23At-definition",compact(get("forced23_1At").body)==="membersforced23_1Tree",get("forced23_1At").full);
 add("code3-predecessor-same-tree",compact(entry.type).endsWith("(rows.getD(b+23)[]).take15∈membersTerminal22Selected16Fresh.forced23_1Tree"),entry.type);
 const general=get("caps_earlier_providers_excluded"),gp=compact(general.body),gt=compact(general.type);
 add("offset-upper-bound",gt.includes("(j0:Nat)(hj0:j0≤31)"),general.type);
 add("one-two-offset-entry",gt.includes(".take(fullDepthj0-2)∈forestMembers(oneSequencej0)∨(rows.getD(b+(22+j0))[]).take(fullDepthj0-1)∈forestMembers(twoSequencej0)"),general.type);
 add("fullDepth-exact",compact(get("fullDepth").body)==="15-(j+1)/4",get("fullDepth").full);
 add("same-actual-guard-supplier",gp.includes("caps_shorter_guardswidthrowshcbhbhw15h27h36"),general.body);
 add("shifted-depth-bounds",gp.includes("∀j:Nat,j≤31-j0→3≤fullDepth(j0+j)∧fullDepth(j0+j)≤width"),"no horizon extension");
 add("shifted-depth-recurrence",gp.includes("fullDepth(j0+(j+1))=fullDepth(j0+j)-advance((22+j0)+j)"),"source phase22+j0+j");
 add("shifted-retained-steps",gp.includes("usingretained_steps(j0+j)(byomega)"),"exact finite constants reused");
 add("shifted-destination-guard",gp.includes("guardSequence(j0+(j+1))((rows.getD(b+((22+j0)+(j+1)))[]).take(fullDepth(j0+(j+1))-2))=true"),"same actual next row");
 add("thirdDepth-offset-equality",gp.includes("22+(j0+(j+1))-21=(j0+(j+1))+1"),"constant-index depth relation");
 add("same-actual-start-cover",gp.includes("Coverrowsb(22+j0)(fullDepth(j0+0))(oneSequence(j0+0))(twoSequence(j0+0))(.leaf.empty)"),"same first/second membership");
 add("exact-offset-sequence-call",gp.includes("caps_sequencewidthrowshcbhb(22+j0)(31-j0)(byomega)(funj=>fullDepth(j0+j))(funj=>oneSequence(j0+j))(funj=>twoSequence(j0+j))(fun_=>(.leaf.empty:Forest))(funj=>guardSequence(j0+j))hdepthhnexthstepshguardshstart"),"all source guards/depth/steps supplied");
 add("final-phase-equality",gp.includes("havehend:(22+j0)+(31-j0)=53:=byomega"),"hj0<=31");
 add("final-index-equality",gp.includes("havehindex:j0+(31-j0)=31:=byomega"),"hj0<=31");
 add("both-endpoint-equalities-rewritten",gp.includes("rw[hend,hindex]athfinal"),"actual phase53 plus forest index31");
 add("final-depths5-6-7",gp.includes("take5∈oneAt53∨(rows.getD(b+53)[]).take6∈twoAt53∨(rows.getD(b+53)[]).take7∈([]:List(ListNat))"),"fullDepth31=7");
 add("phase24-offset2-wrapper",compact(get("caps_earlier_providers24_excluded").body)==="byexactcaps_earlier_providers_excludedwidthrowshcbhbhw15h27h362(bydecide)hentry",get("caps_earlier_providers24_excluded").body);
 add("no-provider-certificate-premise",!/(Certificate|hcode|code\s*:|hcase)/.test(general.type),general.type);
 add("phase24-only-Fresh-conclusion",compact(r24.type).endsWith("(rows.getD(b+24)[]).take15∈membersTerminal22Selected16Fresh.forced24_0Tree"),r24.type);
 add("code3-only-Fresh-conclusion",compact(c3final.type).endsWith("(rows.getD(b+24)[]).take15∈membersTerminal22Selected16Fresh.forced24_0Tree"),c3final.type);
 return c;
}
