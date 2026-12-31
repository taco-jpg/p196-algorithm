function reviewZeroProfile(I,pins){
 const {H,P}=Function(I.HELPER)(), a=JSON.parse(I.API), inv=JSON.parse(I.INVERSE), results=[],contracts=[];
 const eq=(id,x,y)=>results.push({id,pass:JSON.stringify(x)===JSON.stringify(y)});
 const ck=(id,x)=>results.push({id,pass:!!x});
 const clean=s=>s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const count=s=>{const bs=P.assertionBlocks(s);return{declarations:bs.length,arguments:bs.reduce((v,b)=>{const h=P.scanLean(b).split(":=")[0].replace(/^example\s*/,"");return v+P.binderArgs(h.slice(0,P.topColon(h))).length},0),bodies:bs.filter(b=>{const t=P.scanLean(b),p=t.slice(t.indexOf(":=")+2);return /\brfl\b/.test(p)||/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(p)}).length}};
 for(const [name,id]of Object.entries(pins))eq("input."+name,H.ident(I[name]),id);
 for(const [group,ds]of [["public",a.public],["private",a.private],["used",a.used_public]])for(const d of ds){const role=group==="used"?d.owner:"SOURCE",actual=P.apiDecl(I[role],d.name,role,d.kind);contracts.push({group,...actual,owner_identity:H.ident(I[role])});for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq(group+"."+d.name+"."+k,actual[k],d[k]);if(group==="used")eq("owner."+d.name,H.ident(I[role]),d.owner_identity)}
 eq("declarations.own",a.public.length+a.private.length,24);eq("public.count",a.public.length,10);eq("private.count",a.private.length,14);eq("used.count",a.used_public.length,29);
 for(const d of a.copied_private){const role=Object.keys(pins).find(k=>pins[k].git_blob===d.owner),own=P.apiDecl(I.SOURCE,d.name,"SOURCE"),old=P.apiDecl(I[role],d.name,role);eq("helper."+d.name+".own",clean(own.declaration),d.declaration);eq("helper."+d.name+".donor",clean(old.declaration),d.declaration)}
 const generate=Function(I.GENERATOR+";return generateZeroProfileAudits")(), generated=generate(P,I.SOURCE,I.PARENT_FULL);
 eq("audit.public.exact",generated.public,I.PUBLIC);eq("audit.full.exact",generated.full,I.FULL);
 eq("inverse.source",inv.source_creation.body,I.SOURCE);eq("inverse.public",inv.public_creation.body,I.PUBLIC);
 eq("inverse.full.forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix,I.FULL);
 eq("inverse.full.reverse",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length),I.PARENT_FULL);
 const pub=P.assertionBlocks(I.PUBLIC),full=P.assertionBlocks(I.FULL),parent=P.assertionBlocks(I.PARENT_FULL);
 eq("audit.count.public",count(I.PUBLIC),{declarations:10,arguments:118,bodies:8});
 eq("audit.count.full",count(I.FULL),{declarations:351,arguments:3090,bodies:204});
 eq("audit.count.parent",count(I.PARENT_FULL),{declarations:341,arguments:2972,bodies:196});
 parent.forEach((b,i)=>eq("audit.inherited."+i,full[i],b));
 const normal=s=>P.scanLean(s).replace(/exact @/g,"exact ").replace(/\s+/g," ").trim();
 a.public.forEach((d,i)=>{eq("audit.own."+d.name,normal(pub[i]),normal(P.publicExample(d)));eq("audit.append."+d.name,normal(full[parent.length+i]),normal(pub[i]));eq("audit.axioms."+d.name,(I.PUBLIC.match(new RegExp("^#print axioms "+d.qualified.replace(/\./g,"\\.")+"$","gm"))||[]).length,1)});
 const top=P.apiDecl(I.SOURCE,"seventeen_fifteen_nine_cef_profile_gate","SOURCE"),pt=P.apiDecl(I.PARENT_SOURCE,"seventeen_fifteen_nine_cef_gate","PARENT_SOURCE");
 eq("top.original17",top.binders,pt.binders);eq("top.original17.arity",top.arity,17);eq("top.parent.type",inv.parent_result,pt.type);
 ck("top.whole.parent.first",top.type.startsWith("("+pt.type));
 eq("top.parent.call.once",(top.body.match(/\bseventeen_fifteen_nine_cef_gate\b/g)||[]).length,1);
 const decl=n=>P.apiDecl(I.SOURCE,n,"SOURCE");
 ck("profile.whole.parent.first",decl("NineZeroCefProfileData").body.startsWith("NineZeroCefIncomingData"));
 ck("same.count.universal",/^∀ count, 0 < count → i \+ 2 \* count ≤ j →/.test(decl("NineZeroCefProfileRestriction").body));
 ck("same.count.fullwalk",decl("NineZeroCefProfileRestriction").body.includes("TenPhaseWalk W P q h p g u v i count"));
 ck("same.original.exit",decl("NineZeroCefProfileRestriction").body.includes("j = i + 2 * count + 1"));
 ck("same.supplier",decl("refine_supplied_nine_zero_profile").body.includes("old count positive bounded walk nine"));
 ck("conditional.R1R0A0",decl("NineZeroCefProfileData").body.includes("r s = 1 → r (s + 1) = 0 → a s = 0 →"));
 ck("conditional.F.zero.chain",decl("ZeroOneCefConsequences").body.includes("carry b s = 0 → carry c s = 0 → carry e s = 0 →"));
 ck("F.actual.window.retained",decl("ZeroOneCefConsequences").body.includes("ActualAGrowingWindow J L f e s ∧"));
 const f=decl("GrowingZeroProfile").body,arms=f.split(") ∨\n");
 eq("F.two.arms",arms.length,2);ck("F.zero.d.unfixed",!/\bd\s*=/.test(arms[0]));ck("F.zero.nextInner.unfixed",!/\bnextInner\s*=/.test(arms[0]));
 ck("F.high.d.bound",arms[1].includes("d = l"));ck("F.high.nextInner.bound",arms[1].includes("nextInner = l"));
 const bal=decl("reduced_zero_balance").body;ck("balance.signature.reverse",bal.includes("rw [← signature] at balanced"));ck("balance.complete.B.substitution",bal.includes("rw [zeroNow, zeroNext, out2, back0, back1, back2] at balanced"));
 eq("coefficient.kappa",100+10+99-1-10,2*99);
 for(const [name,old,newer]of [["F_out",800,400],["F_outer",80,40],["F_back",792,396],["F_prev",8,4],["F_now",88,44],["F_next",80,40],["F_low",8,4],["F_inner",80,40]])eq("coefficient."+name,old,2*newer);
 ck("source.no.placeholders",!/\b(sorry|admit|axiom|native_decide)\b/.test(P.scanLean(I.SOURCE)));
 eq("source.imports",(I.SOURCE.match(/^import .+$/gm)||[]),["import P196.Direct196Nongrowth.TwoEntryTenNineCoupledCefGate"]);
 const failures=results.filter(x=>!x.pass);
 return {report:{schema:"p196.manager365.zero-profile.independent-checks.v1",status:failures.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",selected:a.selected,checks:results.length,passed:results.length-failures.length,failed:failures.length,failures,results,counts:{public:count(I.PUBLIC),full:count(I.FULL)},qualification:"JavaScript source/API/audit comparisons and coefficient identity only; no Lean parser, elaboration, native proof or enumeration.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}},contracts};
}
return reviewZeroProfile;
