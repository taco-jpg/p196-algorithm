function checkSource(input,H) {
  const checks=[], evidence={};
  function C(name,pass,detail=null){checks.push({name,pass:!!pass,detail});}
  const refs=Object.fromEntries(input.references.map(x=>[x.key,x]));
  for(const r of input.references){
    const h=H(r.text);
    C("complete-reference:"+r.key,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob,{commit:r.commit,path:r.path,bytes:h.bytes});
  }
  const prefix=input.prefix;
  const files=Object.fromEntries(input.current_files.map(p=>[p,refs["current:"+p].text]));
  const api=JSON.parse(files["API_BINDINGS.json"]),ext=JSON.parse(files["TYPE_EXTENSION.json"]),prov=JSON.parse(files["PROVENANCE.json"]),repair=JSON.parse(files["SOURCE_REVIEW_REPAIR.json"]);
  C("two modules and four endpoints",api.modules.length===2&&api.endpoint_count===4);
  C("uncompiled qualification",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false&&api.p196_resolved===false);
  function publicDecls(source,module){
    return [...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>{
      const start=m.index+m[0].length,end=source.indexOf(":= by",start);
      if(end<start)throw Error("missing proof delimiter");
      return {name:m[1],endpoint:module+"."+m[1],raw:source.slice(start,end)};
    });
  }
  const fullMaps={},rawMaps={},argMaps={},callers={};
  for(let mi=0;mi<api.modules.length;mi++){
    const m=api.modules[mi],sp=m.source_path.slice(prefix.length+1),ap=m.audit_path.slice(prefix.length+1),source=files[sp],audit=files[ap];
    const oldSource=refs[mi===0?"old-obstruction":"old-selector"].text;
    const srcH=H(source),audH=H(audit);
    C(m.module+":source pin",JSON.stringify(srcH)===JSON.stringify(m.source));
    C(m.module+":audit pin",JSON.stringify(audH)===JSON.stringify(m.audit));
    C(m.module+":namespace",source.includes("\nnamespace "+m.module+"\n")&&source.includes("\nend "+m.module+"\n"));
    const allowedImports=mi===0?["P196.Foundations.LychrelDigitSums"]:["P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming","P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction"];
    const imports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
    C(m.module+":exact imports",JSON.stringify(imports)===JSON.stringify(allowedImports));
    C(m.module+":audit import",[...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join("\n")===m.module);
    C(m.module+":no proof escape",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(source+"\n"+audit));
    C(m.module+":explicit elaboration settings",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&audit.includes("set_option autoImplicit false"));
    const ds=publicDecls(source,m.module),old=publicDecls(oldSource,m.module);
    C(m.module+":endpoint order",JSON.stringify(ds.map(d=>d.endpoint))===JSON.stringify(m.endpoints));
    C(m.module+":raw API unchanged",JSON.stringify(ds)===JSON.stringify(old));
    const ex=[...audit.matchAll(/^example\b/gm)].map(x=>{const st=x.index+x[0].length,en=audit.indexOf(":= by",st),tail=audit.slice(en+5).match(/^\s*exact ([^\n]+)/);return{raw:audit.slice(st,en),caller:tail?.[1]};});
    C(m.module+":complete imported count",ex.length===ds.length);
    for(let i=0;i<ds.length;i++){
      const d=ds[i],args=m.argument_order[d.endpoint],call=d.endpoint+" "+args.join(" ");
      C(d.name+":complete source API",d.raw===m.raw_public_types[d.endpoint]);
      C(d.name+":complete imported API",ex[i]?.raw===d.raw&&d.raw===m.raw_expanded_types[d.endpoint]);
      C(d.name+":exact caller",ex[i]?.caller===call,{count:args.length});
      C(d.name+":explicit argument count",m.explicit_argument_counts[d.endpoint]===args.length&&args.length===input.expected_arguments[d.endpoint].length&&JSON.stringify(args)===JSON.stringify(input.expected_arguments[d.endpoint]));
      rawMaps[d.endpoint]=d.raw;fullMaps[d.endpoint]=d.raw.trim();argMaps[d.endpoint]=args;callers[d.endpoint]=call;
    }
    const sourceAxioms=[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    const auditAxioms=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    C(m.module+":source axioms commands",JSON.stringify(sourceAxioms)===JSON.stringify(m.endpoints));
    C(m.module+":audit axioms commands",JSON.stringify(auditAxioms)===JSON.stringify(m.endpoints));
  }
  const ob=files["sources/TenThreeTwelveZeroObstruction.lean.txt"],sel=files["sources/OneFourSixThreeDiagonalSelection.lean.txt"],donor=refs["donor"].text;
  for(const [name,body] of Object.entries(input.literal_helpers)){
    C("literal private donor:"+name,donor.includes(body)&&ob.includes(body));
    const p=prov.literal_private_helpers.find(x=>x.name===name);
    C("private donor pin:"+name,!!p&&p.bytes===H(body).bytes&&p.sha256===H(body).sha256&&p.git_blob===H(body).git_blob);
  }
  C("exactly eleven copied private declarations",Object.keys(input.literal_helpers).length===11&&prov.literal_private_helpers.length===11);
  C("actual donor pin",prov.private_helper_donor.commit===refs.donor.commit&&prov.private_helper_donor.path===refs.donor.path&&prov.private_helper_donor.git_blob===H(donor).git_blob);
  const parentApi=JSON.parse(refs["parent-api"].text),peer=JSON.parse(refs["parent-genuine"].text),parentEndpoint=ext.parent_endpoint;
  C("literal parent retained type",ext.parent_raw_type===parentApi.raw_public_types[parentEndpoint]);
  C("actual parent genuine",peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.module==="P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming"&&peer.checks_failed===0&&peer.blockers.length===0&&peer.raw_public_types[parentEndpoint]===ext.parent_raw_type);
  C("parent native still pending",peer.native_acceptance!==true);
  const selectorEndpoint=api.modules[1].endpoints[0];
  C("full reversible parent append",ext.parent_raw_type+ext.addition===rawMaps[selectorEndpoint]&&ext.selected_raw_type===rawMaps[selectorEndpoint]);
  C("exact 23-byte appended condition",ext.addition==="∧ (b = 0 → c = e)  "&&H(ext.addition).bytes===23&&ext.addition_bytes===23);
  C("retained type lengths",H(ext.parent_raw_type).bytes===1230&&H(ext.selected_raw_type).bytes===1253&&ext.parent_raw_type_bytes===1230&&ext.selected_raw_type_bytes===1253);
  C("same predecessor caller",sel.includes("(k-1) L c e p hcanP (by omega) hc he hec hp.1 hp1 hp.2.2.1 hp.2.2.2"));
  C("parent called exactly once",sel.split(parentEndpoint).length===2);
  C("conditional remains inside same bit witnesses",rawMaps[selectorEndpoint].includes("∃ b c e f : Nat")&&rawMaps[selectorEndpoint].endsWith("(L = 8 → f = e) ∧ (b = 0 → c = e)  "));
  for(const r of repair.changes.filter(x=>x.before&&x.after)){
    const old=refs[r.file.includes("Diagonal")?"old-selector":"old-obstruction"].text;
    C("one exact proof repair:"+r.endpoint,old.split(r.before).length===2&&old.replace(r.before,r.after)===files[r.file]);
  }
  C("corrected selector simplification",sel.includes("simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hp.2.1"));
  C("equality cases preserve false elimination",ob.includes("by_cases heq : c = e")&&ob.includes("exact False.elim\n      (actual196_ten_three_twelve_zero_impossible"));
  C("both predecessor growth cases",ob.includes("by_cases hng : carry p L = 0")&&ob.includes("have hg : carry p L = 1 := by omega"));
  C("full actual predecessor joins",ob.includes("((hjoin 0 (by omega)).trans h0)")&&ob.includes("((hjoin 3 (by omega)).trans h3)"));
  function ng(x,lo,hi,y,a,b){return x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;}
  const third=[],fourth=[],heads=[],growThird=[],positive=[];
  for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
    if(ng(x,0,1,12,a,b))third.push([x,a,b]);
    if(ng(x,1,0,0,a,b))fourth.push([x,a,b]);
    if(10+10*a===x+1&&Math.floor((x+b)/10)===1)heads.push([x,a,b]);
    if(a===Math.floor((x+b)/10)&&((x+1)%10+(13+a)%10)===12)growThird.push([x,a,b]);
  }
  for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)positive.push([b,c,(8+9*b+c)%10]);
  C("new scalar nongrowing third",JSON.stringify(third)==="[[16,1,0]]");
  C("new scalar impossible fourth",fourth.length===0);
  C("new scalar growing head",JSON.stringify(heads)==="[[9,0,1]]");
  C("new scalar growing third",growThird.length===4&&growThird.every(([x,b])=>x===8+9*b));
  C("new scalar positive fourth summand",positive.length===4&&positive.every(x=>x[2]>0));
  evidence.scalar={qualification:"Finite arithmetic checks support source review only; no Lean acceptance.",third,fourth,heads,growThird,positive};
  evidence.full_public_types=fullMaps;evidence.raw_public_types=rawMaps;evidence.argument_order=argMaps;evidence.audit_callers=callers;
  return {checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,evidence};
}
module.exports={checkSource};
