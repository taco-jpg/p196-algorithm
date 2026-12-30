export function run(I) {
  const pin=new Function(I.integrity_source+";return pin;")();
  const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
  const exact=(s,p)=>{const q=pin(s);return q.blob===(p.git_blob??p.blob??p.sha)&&
    (p.bytes===undefined||q.bytes===p.bytes)&&(p.sha256===undefined||q.sha256===p.sha256);};
  const strip=s=>{let out="",depth=0,line=false,quote=false,escape=false;
    for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}
        else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
      if(quote){out+=" ";if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
      if(c==='"'){quote=true;out+=" ";continue;}out+=c;
    }return out;};
  const balanced=s=>{const stack=[],closes={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(const c of strip(s)){if("([{⟨".includes(c))stack.push(c);else if(c in closes){if(stack.pop()!==closes[c])return false;}}
    return stack.length===0;};
  const imports=s=>[...strip(s).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  const decl=(s,name)=>{const m=new RegExp("^(?:private\\s+)?(?:def|theorem|lemma)\\s+"+name+"\\b","m").exec(s);
    if(!m)return null;const begin=m.index,end=s.indexOf(":=",begin);return end<0?null:s.slice(begin,end).trim();};
  const defBody=(s,name)=>{const m=new RegExp("^def "+name+"\\b","m").exec(s);if(!m)return null;
    const b=s.indexOf(":=",m.index)+2,rest=s.slice(b),end=rest.search(/\n\n(?:theorem|end)\b/);
    return rest.slice(0,end<0?rest.length:end).replace(/^\n/,"").trimEnd();};

  add("exact selected source",exact(I.source,I.source_pin));
  add("exact complete full-two audit",exact(I.audit,I.audit_pin));
  add("selected source delimiters",balanced(I.source));
  add("audit delimiters",balanced(I.audit));
  add("two project imports only",eq(imports(I.source),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn","P196.Actual196TwoFourteenPZeroAOneNineNineEleven"]));
  add("audit target import",eq(imports(I.audit),["P196.Direct196Overflow.BFourNineFifteenOneNongrowing"]));
  const clean=strip(I.source);
  add("source has no unchecked proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
  add("no custom predicate",!/^(?:private\s+)?def\s/m.test(clean));
  add("exact two public theorem names",eq([...clean.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),Object.keys(I.expected_headers)));
  const examples=[...I.audit.matchAll(/\nexample\s+([\s\S]*?)\s*:= by/g)].map(m=>"theorem "+m[1]);
  add("two full audit examples",examples.length===2);
  for(const[n,h]of Object.entries(I.expected_headers)){
    add("full source contract "+n,norm(decl(I.source,n)??"")===norm(h));
    const index=Object.keys(I.expected_headers).indexOf(n);
    add("full audit contract "+n,norm((examples[index]??"").replace(/^theorem\s/,""))===norm(h.replace(new RegExp("^theorem\\s+"+n+"\\s*"),"")));
    add("source axiom print "+n,clean.includes("#print axioms "+n));
    add("audit axiom print "+n,I.audit.includes("#print axioms Direct196Overflow.BFourNineFifteenOneNongrowing."+n));
  }
  for(const[m,s]of Object.entries(I.accepted_sources))add("accepted source identity "+m,exact(s,I.accepted_pins[m]));
  for(const[n,a]of Object.entries(I.api_headers))add("accepted API "+n,norm((decl(I.accepted_sources[a.module],n)??"")+":=")===norm(a.header));
  for(const[n,m]of [
    ["NgCell","P196.Direct196Overflow.BTenEighteenZeroNineReturn"],
    ["ng_cell","P196.Direct196Overflow.BTenEighteenZeroNineReturn"],
    ["ng_old_inverse","P196.Direct196Overflow.BTenEighteenZeroNineReturn"],
    ["actual_room_five_of_three","P196.Direct196Overflow.BTenEighteenZeroNineReturn"],
    ["five_fifteen_source_boundary","P196.Actual196TwoFourteenPZeroAOneNineNineEleven"]
  ])add("private supplier declaration "+n,decl(I.accepted_sources[m],n)!==null);
  add("official private-name constructor",I.source.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  add("BTen private namespace",I.source.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  add("Nine private namespace",I.source.includes("let space := "+String.fromCharCode(96)+"Actual196TwoFourteenPZeroAOne"));
  const onlyNine=I.source.slice(I.source.indexOf("have emit2 : nextColumns q K 2=9"),I.source.indexOf("have emit3 : nextColumns q K 3=11"));
  add("neutral-nine uses its actual 1/1 cell",onlyNine.includes("q K 2 1 1 9")&&onlyNine.includes("ng_one_one_nine")&&!onlyNine.includes("ng_old_inverse"));
  add("final clock uses final actual row",I.source.includes("actual_width_four_positive (((t-1)-1)-1) K k (by omega) canK"));
  add("final terminal API same row",I.source.includes("actual_one_large_impossible (((t-1)-1)-1) K k")&&I.source.includes("positiveK (by omega) canK firstK (by omega)"));
  add("three actual equal-width NG links",([...I.source.matchAll(/actual_nongrowing_four_relation/g)]).length===4&&I.source.includes("(t-1) H 6 12 14 5 h roomH canH headH")&&I.source.includes("((t-1)-1) J 3 6 7 2 j roomJ canJ headJ"));
  add("all intermediate widths retained",["roomH : 5≤H","roomJ : 5≤J","roomK : 5≤K"].every(x=>I.source.includes(x)));
  add("growing source terminal reverse carry",I.source.includes("tail3.outer_carry")&&I.source.includes("have reverse : (C+d)/10=1"));
  add("ordered low/source normalization",I.source.includes("rw [first.2,first.1] at hvB"));
  add("selected source full output map",I.source.includes("maps 4")===false&&I.source.includes("(∀ i, i<L → nextColumns (columnSum x K) K i=columnSum d L i)"));
  add("original growing arithmetic packet only reused",I.prior_arithmetic_map==="d3af4c234a661bc73e5a7805d6cbe7a1d9d1ad12");
  add("bounded task limits",eq(I.limits,{whole_math_peer:false,native_actions:0,provider_replays:0,source_edits:0}));
  return {schema:"p196.g49151.bounded-readiness-result.v1",checks,check_count:checks.length,pass_count:checks.filter(c=>c.pass).length,fail_count:checks.filter(c=>!c.pass).length};
}
