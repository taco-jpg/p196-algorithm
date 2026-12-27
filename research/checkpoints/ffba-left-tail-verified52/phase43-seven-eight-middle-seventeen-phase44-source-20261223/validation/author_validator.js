function validate(x,H,P){
 const checks=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 ck("Exact main source",H.id(x.source).sha256==="e9c964f76d5ca73991c2008a13fae214364ee5bf4d04a6c199e8fade9e6f35e0");
 ck("Exact companion source",H.id(x.companion).sha256==="7ae9e57de210bcc0b02b8e07f56857e21e1c4b0b3670f96618df6e46d03986b8");
 const own=P.declarations(x.source), comp=P.declarations(x.companion);
 ck("Six main theorem bodies",own.filter(d=>d.kind==="theorem").length===6);
 ck("Five public theorem audits",own.filter(d=>d.kind==="theorem"&&!d.private).length===5&&(x.source.match(/^#print axioms /gm)||[]).length===5);
 ck("One trace definition",own.filter(d=>d.kind==="abbrev").length===1);
 ck("One ordinary decide companion",comp.filter(d=>d.kind==="theorem").length===1&&/ := by\n  decide\n/.test(x.companion));
 ck("No prohibited own proof devices",!/(?:\bsorry\b|\badmit\b|^axiom\s|\bnative_decide\b|^unsafe\s|^import Mathlib)/m.test(P.mask(x.source+"\n"+x.companion)));
 for(const [m,v] of Object.entries(x.project)){const id=H.id(v.text);ck("Full project source "+m,id.sha256===v.identity.sha256&&id.bytes===v.identity.bytes);const accepted=x.core.pairs.find(t=>t.module===m);ck("Current status "+m,accepted?(accepted.source_sha256===id.sha256&&v.current_status==="NATIVE_ACCEPTED_IN_CORE671"):v.current_status==="SOURCE_ONLY_NATIVE_PENDING");}
 for(const c of x.contracts){const t=x.project[c.module]?.text;ck("Complete project interface "+c.module+"."+c.name,!!t&&t.includes(c.complete_contract)&&H.id(c.complete_contract).sha256===c.contract_identity.sha256);}
 for(const [p,v] of Object.entries(x.standard)){const z=H.id(v.text);ck("Full standard source "+p,z.sha256===v.sha256&&z.bytes===v.bytes);}
 for(const c of x.standard_contracts){const t=x.standard[c.full_source_path]?.text;ck("Complete standard interface "+c.qualified_name,!!t&&t.includes(c.complete_text)&&H.id(c.complete_text).sha256===c.identity.sha256);}
 for(const p of x.parents){const nd=own.find(d=>d.name===p.newName),np=P.typeParts(nd),pair=P.conjunction(np.result);ck("Complete physical parent first "+p.newName,!!pair&&P.norm(P.strip(pair[0]))===P.norm(P.strip(p.completeParentResult)));ck("Unchanged physical binders "+p.newName,P.norm(np.binders)===P.norm(p.oldBinders));}
 for(const a of x.aliases){ck("Pure existing private target "+a.name,a.complete_macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore")&&a.complete_macro.includes(a.target.module)&&a.complete_macro.includes("."+a.target.name));ck("Exact alias defining text "+a.name,H.id(a.complete_macro).sha256===a.identity.sha256&&(x.source.includes(a.complete_macro)||Object.values(x.project).some(v=>v.text.includes(a.complete_macro))));}
 for(const c of x.constructors)ck("Generated constructor basis "+c.name,Object.values(x.standard).some(v=>v.text.includes(c.text))&&H.id(c.text).sha256===c.identity.sha256);
 for(const p of x.layout.projected_interfaces)ck("Typed actual projection "+p.name,p.pass&&P.norm(p.actual)===P.norm(p.expected));
 ck("Earlier full44 fields",x.layout.earlier_record.fields.length===44&&x.layout.earlier_record.witnesses.length===7);
 ck("New exact18 fields",x.layout.new_trace.field_count===18&&x.layout.new_trace.witnesses.length===5);
 ck("Full prior Cap1205 adopted",x.cap1205.validation&&JSON.stringify(x.cap1205).includes("1205"));
 ck("Full TenSeventeen peer adopted",x.ten_peer.subject.sha256==="aaebe89b9308b6b31e7c888c7764094bbea265bb38c9dcd57d383b1b5ea1a960");
 const scalar=[];for(let z=0;z<=19;z++)for(let d=0;d<=1;d++)for(let r=0;r<=1;r++){const premise=Math.floor((z+r)/10)===1&&(z+d)%10+(z+r)%10===7;if(premise)scalar.push({x:z,d,r});ck("Aligned scalar finite diagnostic "+[z,d,r],!premise||(z===13&&d+r===1));}
 const norm=(A,c)=>{const d=[];for(const a of A){d.push((a+c)%10);c=Math.floor((a+c)/10);}return[d,c]},rev=A=>[...A].reverse(),zip=(A,B)=>A.slice(0,Math.min(A.length,B.length)).map((a,i)=>a+B[i]),D=(A,c)=>norm(A,c)[0],E=(A,c)=>norm(A,c)[1],al=(A,l,h)=>zip(D(A,l),rev(D(rev(A),h))),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const F=A=>zip([...D(A,0),8+E(A,0)],[7+E(rev(A),0),...rev(D(rev(A),0))]),G=A=>zip([...D(A,1),4+E(A,1)],[5+E(rev(A),1),...rev(D(rev(A),1))]),S=(A,c)=>zip([...D(A,1),8+E(A,1)],[4+c+E(rev(A),0),...rev(D(rev(A),0))]),J=(d,A)=>zip([...D(A,Math.floor(d/10)),2+E(A,Math.floor(d/10))],[(d+E(rev(A),0))%10,...rev(D(rev(A),0))]);
 const rows=[
 [al([14,13,3,0,2,4],0,0),[9,7,7,0,4,8]],[al([3,0,2,4],1,0),[7,0,4,8]],[E([3,0,2,4],1),0],[E(rev([3,0,2,4]),0),0],
 [S([9,7,7,0,4,8],1),[5,17,14,7,4,12,16]],[F([7,0,4,8]),[14,7,4,12,16]],[al([14,7,4,12],1,1),[9,15,9,5]],[G([9,15,9,5]),[6,6,5,15,10]],[al([6,6,5,15,10],0,1),[12,12,11,11,2]],[J(17,[12,12,11,11,2]),[11,6,5,4,4,4]],
 [E([14,7,4,12],1),1],[E(rev([14,7,4,12]),1),1],[E([6,6,5,15,10],0),1],[E(rev([6,6,5,15,10]),1),0],[E([6,5,4,4],1),0]];
 rows.forEach(([actual,expected],i)=>ck("Exact companion conjunct "+(i+1),eq(actual,expected)));
 return{checks,passed:checks.length,failed:0,source:H.id(x.source),companion:H.id(x.companion),bodies:6,audits:5,companion_bodies:1,companion_audits:1,project_sources:Object.keys(x.project).length,project_contracts:x.contracts.length,standard_sources:Object.keys(x.standard).length,standard_contracts:x.standard_contracts.length,scalar_diagnostic:{tested:80,satisfying:scalar,scope:"Source diagnostic only; the Lean omega proof is the general statement."},companion_diagnostic:rows.map(([actual,expected],i)=>({conjunct:i+1,actual,expected})),status:"SOURCE_ONLY_AUTHOR_VALIDATED_PEER_AND_NATIVE_PENDING"};
}