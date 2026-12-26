
function verifySharpWidthPeer(input) {

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}



  const checks=[],assert=(x,m="independent check failed")=>{if(!x)throw Error(m);};
  const test=(name,fn)=>{try{const detail=fn();checks.push({name,status:"PASS",detail:detail??null});}catch(e){throw Error(name+": "+String(e.message||e));}};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const source=input.source.text,parent=input.parent.text,foundation=input.foundation.text;
  const api=JSON.parse(input.api.text),types=JSON.parse(input.types.text),inverse=JSON.parse(input.inverse.text);
  const simple=s=>s.replace(/\s+/g,"");
  const decl=(s,name)=>{
    const start=new RegExp("^(?:private )?(?:def|theorem|lemma|abbrev) "+name+"\\b","m").exec(s);
    assert(start,"missing "+name);const tail=s.slice(start.index),end=/\n(?=(?:private )?(?:def|theorem|lemma|abbrev|namespace|end)\b|#print)/.exec(tail);
    return tail.slice(0,end?end.index:tail.length).replace(/\/-[\s\S]*$/,"").trim();
  };
  const strip=s=>{
    s=s.trim();
    while(s.startsWith("(")&&s.endsWith(")")){
      let d=0,last=-1;
      for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){last=i;break;}}
      if(last!==s.length-1)break;s=s.slice(1,-1).trim();
    }
    return s;
  };
  const split=(s,token)=>{
    s=strip(s);let depth=0,start=0,out=[];
    for(let i=0;i<s.length;i++){
      if("([{".includes(s[i]))depth++;
      if(")]}".includes(s[i]))depth--;
      if(depth===0&&s.slice(i,i+token.length)===token){out.push(s.slice(start,i).trim());start=i+token.length;}
    }
    out.push(s.slice(start).trim());return out;
  };
  const body=(s,n)=>decl(s,n).split(":=")[1].trim();
  const header=(s,n)=>{const p=s.indexOf("theorem "+n+"\n"),e=s.indexOf(" := by",p);assert(p>=0&&e>p);return s.slice(p,e);};
  const parseHeader=h=>{
    const first=/^theorem\s+(\w+)/.exec(h);assert(first);let i=first[0].length,args=[];
    for(;;){
      while(/\s/.test(h[i]||""))i++;
      if(h[i]===":")return {name:first[1],args,binders:h.slice(first[0].length,i),result:h.slice(i+1).trim()};
      assert(h[i]==="(","unexpected binder");let start=++i,depth=1;
      while(depth&&i<h.length){if(h[i]==="(")depth++;if(h[i]===")")depth--;i++;}
      assert(depth===0);const binding=h.slice(start,i-1),colon=binding.indexOf(":");assert(colon>0);
      args.push(...binding.slice(0,colon).trim().split(/\s+/));
    }
  };
  const name="four_incoming_ten_four_eighteen_nine_sharp_widths",oldName="four_incoming_ten_four_eighteen_nine_sixth_column_return";
  const h=header(source,name),old=header(parent,oldName),p=parseHeader(h),prior=parseHeader(old);
  const expectedArgs=["v","c","b","a","V","C","B","A","hv","hc","hb","ha","hVC","hCB","hBA","hvc","hcb","hba","hW","h0","h1","h2","h3"];
  const fieldValue=(fields,lhs)=>{
    const normalized=simple(lhs);
    const row=fields.find(f=>simple(f).split("=")[0]===normalized);
    assert(row,"missing scalar field "+lhs);const rhs=row.slice(row.indexOf("=")+1).trim();
    assert(/^\d+$/.test(rhs),"not a fixed scalar "+row);return Number(rhs);
  };
  const sixth=split(body(parent,"SixthColumnSplit"),"∧");
  const branches=split(sixth[4],"∨").map(x=>split(x,"∧"));
  const oldest=split(body(parent,"OldestSixthNine"),"∨").map(x=>split(x,"∧"));
  test("All nineteen supplied immutable records have exact Git identities",()=>{
    const records=Object.entries(input).filter(([,v])=>v&&typeof v==="object"&&typeof v.text==="string");
    for(const [k,row]of records)assert(gitBlob(row.text)===row.git_blob,k);
    assert(records.length===19);return{records:records.length};
  });
  test("All23 caller inputs retain exact order and literal types",()=>{
    assert(p.args.length===23&&same(p.args,expectedArgs)&&same(prior.args,expectedArgs));
    assert(p.binders===prior.binders);
  });
  test("Complete rawSixth conclusion is the first returned conjunct",()=>{
    const appended="14 ≤ C ∧ 13 ≤ V ∧ C = V + 1 ∧ B = C ∧ A = C ∧\n    nextWidth a A = C ∧ 14 ≤ nextWidth a A";
    assert(p.result==="("+prior.result+") ∧\n    "+appended);
    assert(types.retained_parent.full_public_type===old&&types.retained_parent.full_result===prior.result);
  });
  test("One unchanged full23 parent call preserves its proof before decomposition",()=>{
    const call=oldName+"\n    "+expectedArgs.join(" ");
    assert(source.split(call).length-1===1);
    assert(source.includes("have hRetained := hOld\n  obtain ⟨hFifth, hSixth⟩ := hOld"));
    assert(source.includes("exact ⟨hRetained, hC14, hV13, hVplus.symm, hBC, hAC, hTarget, by omega⟩"));
  });
  test("Source API and full-type fields match the complete source",()=>{
    assert(api.endpoints.length===1&&types.endpoints.length===1);
    assert(api.endpoints[0].full_public_type===h&&types.endpoints[0].full_public_type===h);
    assert(types.endpoints[0].result===p.result&&same(api.endpoints[0].argument_order,expectedArgs));
    assert(api.endpoints[0].explicit_argument_count===23&&types.new_caller_premises.length===0);
  });
  test("Unspecialized imported audit has one full result and one complete call",()=>{
    const a=input.audit.text,example=h.replace("theorem "+name,"example");
    assert(a.split(example+" := by").length-1===1);
    assert(a.includes("exact "+name+" "+expectedArgs.join(" ")));
    assert(a.includes("#check @P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSharpWidths."+name));
    assert([...a.matchAll(/^example\b/gm)].length===1);
  });
  test("Imports, source pins and selected transitiveClock are honest",()=>{
    const imports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
    assert(same(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn"]));
    assert(api.sources[0].source_git_blob===input.source.git_blob&&api.full_imported_audit.git_blob===input.audit.git_blob&&api.full_types_git_blob===input.types.git_blob);
    assert(api.relevant_transitive_source_pins["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"]===input.clock.git_blob&&input.clock.git_blob==="5207a3b59edc247497c92b80195729de356335ed");
  });
  test("All imported support definitions are nonempty and source-bound",()=>{
    const d=api.imported_support_definitions;
    for(const v of Object.values(d))assert(typeof v==="string"&&v.trim().length>20);
    assert(parent.includes(d.SixthColumnSplit)&&parent.includes(d.OldestSixthNine));
    assert(input.fifth.text.includes(d.OldestFourteenFifth)&&input.raw_return.text.includes(d.raw_return_block)&&input.clock.text.includes(d.TwoElevenIncomingClockProfile));
  });
  test("Raw and clock decompositions preserve width and clock orientations",()=>{
    const r=split(body(input.raw_return.text,"FourIncomingReturn"),"∧");
    assert(r.length===9&&simple(r[0])==="B=A"&&simple(r[1])==="C=B");
    const q=split(body(input.clock.text,"TwoElevenIncomingClockProfile"),"∧");
    assert(q.length===14&&simple(q[2])==="V+1=Q"&&simple(q[3])==="carryvV=1"&&simple(q[4])==="carryqQ=0");
    assert(split(body(input.raw_return.text,"NearestProfile"),"∧").length===15);
    assert(split(body(input.raw_return.text,"SecondProfile"),"∧").length===14);
    assert(split(body(input.raw_return.text,"ThirdProfile"),"∧").length===14);
  });
  test("Fifth result already provides the initial width lower bounds",()=>{
    assert(prior.result.includes("11 ≤ C ∧ 10 ≤ V ∧ OldestFourteenFifth v V"));
    assert(source.includes("hC11Bound, hV10Bound, hFifthOldest"));
  });
  test("Sixth branches retain every carry correlation",()=>{
    assert(sixth.length===5&&branches[0].length===11&&branches[1].length===10);
    assert(fieldValue(branches[0],"c 5")===8&&fieldValue(branches[0],"v 4")===18&&fieldValue(branches[0],"v 5")===9);
    assert(fieldValue(branches[0],"carry v 6")===1&&fieldValue(branches[0],"carry v (V-6)")===0);
    assert(fieldValue(branches[1],"c 5")===9&&fieldValue(branches[1],"carry c 6")===1);
    assert(fieldValue(branches[1],"carry b 6")===0&&fieldValue(branches[1],"carry b (B-6)")===1&&fieldValue(branches[1],"carry c (C-6)")===0);
  });
  test("OldestSixthNine has exact correlated states, including second high6=1",()=>{
    assert(oldest.length===2&&oldest[0].length===3&&oldest[1].length===5);
    assert(fieldValue(oldest[0],"v 5")===0&&fieldValue(oldest[0],"carry v 6")===0);
    assert(fieldValue(oldest[1],"v 5")===9&&fieldValue(oldest[1],"carry v 6")===1&&fieldValue(oldest[1],"carry v (V-6)")===1);
  });
  test("Admissibility supplies exact reflection and odd-centre parity",()=>{
    const a=decl(foundation,"Admissible");
    assert(a.includes("q i = q (L - 1 - i)")&&a.includes("i = L - 1 - i → q i % 2 = 0"));
    assert(source.includes("hv.2.2.2.1 4 (by omega)")&&source.includes("hc.2.2.2.2 5 (by omega) (by omega)")&&source.includes("hv.2.2.2.2 5 (by omega) (by omega)"));
  });
  test("The two Foundation centre identities are applied to their exact clocks",()=>{
    assert(decl(foundation,"even_center_overflow").includes("nextColumns q (2 * k) k = 2 * extended q (2 * k) k"));
    assert(decl(foundation,"odd_center_no_overflow").includes("nextColumns q (2 * k + 1) k = 2 * ((q k + carry q k) % 10)"));
    assert(decl(foundation,"extended").includes("if i < L then output q i else carry q L"));
    assert(source.includes("even_center_overflow v 6 hvGrow12")&&source.includes("odd_center_no_overflow c 6 hcNongrow13"));
  });

  const cases=[];
  const b8=branches[0],b9=branches[1];
  const v4=fieldValue(b8,"v 4"),v5=fieldValue(b8,"v 5"),c5=fieldValue(b9,"c 5");
  cases.push({label:"C11_c5_8",C:11,V:10,mirror_index:10-1-4,left:v4,right:v5,contradiction:10-1-4===5&&v4!==v5});
  cases.push({label:"C11_c5_9",C:11,centre:5,reflected_index:11-1-5,value:c5,residue:c5%2,contradiction:11-1-5===5&&c5%2!==0});
  cases.push({label:"C12_c5_8",C:12,V:11,centre:5,reflected_index:11-1-5,value:v5,residue:v5%2,contradiction:11-1-5===5&&v5%2!==0});
  cases.push({label:"C12_c5_9",C:12,low_index:6,reflected_index:12-6,low:fieldValue(b9,"carry c 6"),high:fieldValue(b9,"carry c (C-6)"),contradiction:12-6===6&&fieldValue(b9,"carry c 6")!==fieldValue(b9,"carry c (C-6)")});
  cases.push({label:"C13_c5_8",C:13,V:12,low_index:6,reflected_index:12-6,low:fieldValue(b8,"carry v 6"),high:fieldValue(b8,"carry v (V-6)"),contradiction:12-6===6&&fieldValue(b8,"carry v 6")!==fieldValue(b8,"carry v (V-6)")});
  for(const [i,oldestCase] of oldest.entries()){
    const V=12,C=13,B=13,coefficient=fieldValue(oldestCase,"v 5"),low=fieldValue(oldestCase,"carry v 6");
    const c6=2*((coefficient+low)%10),cl6=fieldValue(b9,"carry c 6");
    const b6=2*((c6+cl6)%10),bl6=fieldValue(b9,"carry b 6"),bh6=fieldValue(b9,"carry b (B-6)");
    const next=Math.floor((b6+bl6)/10);
    cases.push({label:"C13_c5_9_oldest_"+i,C,V,B,v_mirror_index:V-1-6,v5:coefficient,v_low6:low,c6,c_low6:cl6,b6,b_low6:bl6,b_next_cut:7,computed_b_next:next,required_reflected_b_cut:B-6,required_b_value:bh6,
      contradiction:V-1-6===5&&6<C&&6<B&&c6===0&&b6===2&&B-6===7&&next!==bh6});
  }
  for(const row of cases)test("Independent prescribed centre case "+row.label,()=>{assert(row.contradiction);return row;});
  test("Exactly seven prescribed cases are checked without a graph or free-state census",()=>{
    assert(cases.length===7&&input.actions.census===0);
    assert(same([...source.matchAll(/by_cases hC(\d+) : C = (\d+)/g)].map(x=>[Number(x[1]),Number(x[2])]),[[11,11],[12,12],[13,13]]));
  });
  test("Width13 uses the supplied v→c and c→b joins at valid index6",()=>{
    assert(source.includes("simpa only [hV12] using hvc 6 (by omega)"));
    assert(source.includes("simpa only [hC13] using hcb 6 (by omega)"));
    assert(source.includes("have h65 : v 6 = v 5")&&source.includes("rw [h65] at hVcentre"));
    assert(!source.includes("hba 6")&&!/\ba 6\b/.test(source));
  });
  test("Width13 final contradiction uses b low6 and the exact reflected high7",()=>{
    assert(source.includes("simpa only [hB13, Nat.reduceSub] using hbh6"));
    assert(source.includes("have hbStep : carry b 7 = (b 6 + carry b 6) / 10 := rfl"));
    assert(source.includes("rw [hb6, hbl6] at hbStep"));
    assert(decl(foundation,"carry").includes("| i + 1 => (q i + carry q i) / 10"));
  });
  test("All literal centre changes are definitionally supported at widths12 and13",()=>{
    assert(2*6===12&&2*6+1===13&&6<12);
    assert(source.includes("change nextColumns v 12 6 =\n              2 * ((v 6 + carry v 6) % 10) at hVcentre"));
    assert(source.includes("change nextColumns c 13 6 =\n              2 * ((c 6 + carry c 6) % 10) at hCcentre"));
  });
  test("Final widths preserve equality directions and the original aNG clock",()=>{
    assert(source.includes("have hBC : B = C := hCBeq.symm"));
    assert(source.includes("simpa only [nextWidth, haNG, if_true] using hAC"));
    assert(decl(foundation,"nextWidth").includes("if carry q L = 0 then L else L + 1"));
    assert(types.appended_result==="14 ≤ C ∧ 13 ≤ V ∧ C = V + 1 ∧ B = C ∧ A = C ∧ nextWidth a A = C ∧ 14 ≤ nextWidth a A");
  });
  test("No new hypotheses, helper axioms, native evaluation or proof holes",()=>{
    assert(!/^(?:private )?(?:axiom|opaque|instance|elab|macro|def|abbrev)\b/m.test(source));
    assert(!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(source)&&!/^#eval\b/m.test(source));
    assert([...source.matchAll(/^theorem\b/gm)].length===1&&types.native_checked===false);
    assert(api.new_support_definitions.length===0&&types.new_caller_premises.length===0);
  });
  test("Proof options are unchanged from the exact parent",()=>{
    assert(same([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...parent.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
    assert(source.includes("#print axioms "+name));
  });
  test("All four complete creation inverses reconstruct literal selected files",()=>{
    const expected=[input.source.text,input.api.text,input.types.text,input.audit.text];
    assert(inverse.creations.length===4);
    inverse.creations.forEach((r,i)=>{
      assert(r.before===""&&r.after===expected[i]&&r.git_blob===gitBlob(expected[i]));
      assert(r.before_git_blob===gitBlob("")&&r.after_git_blob===gitBlob(expected[i])&&r.bytes===utf8(expected[i]).length);
      assert(r.after.slice(0,r.after.length)==expected[i]);
    });
  });
  test("Four source append stages reproduce every byte and reverse to empty",()=>{
    let s="";assert(inverse.source_append_derivation.stages.length===4);
    for(const r of inverse.source_append_derivation.stages){
      assert(r.position===s.length&&r.before===s&&r.before_git_blob===gitBlob(s));
      s+=r.inserted;assert(r.after===s&&r.after_git_blob===gitBlob(s));
    }
    assert(s===source);
    for(const r of [...inverse.source_append_derivation.stages].reverse()){
      assert(s===r.after&&s.slice(r.position)===r.inserted);s=s.slice(0,r.position);assert(s===r.before);
    }
    assert(s==="");
  });
  test("Two full-header stages preserve complete caller and result boundaries",()=>{
    const d=inverse.full_header_derivation;let s=d.before;assert(s===old&&d.stages.length===2);
    for(const r of d.stages){
      assert(r.positions.length===1&&r.occurrences===1&&gitBlob(s)===r.before_git_blob);
      const at=r.positions[0];assert(s.slice(at,at+r.before.length)===r.before);
      s=s.slice(0,at)+r.after+s.slice(at+r.before.length);assert(gitBlob(s)===r.after_git_blob);
    }
    assert(s===h&&d.after===h);
    for(const r of [...d.stages].reverse()){
      const at=r.positions[0];assert(s.slice(at,at+r.after.length)===r.after);
      s=s.slice(0,at)+r.before+s.slice(at+r.after.length);assert(gitBlob(s)===r.before_git_blob);
    }
    assert(s===old&&inverse.changes_to_existing_sources.length===0);
  });
  test("Existing finite13-to14 sharpness reference stays separate and unexecuted",()=>{
    assert(input.existing_control.git_blob==="10c43612104c212b8f13d577a6d68b7f6c7e110a");
    assert(input.existing_control.text.includes("def controlWidth (r : Nat) : Nat := if r = 0 then 13 else 14"));
    assert(input.existing_control.text.includes("It has seed residues4 modulo11 and0 modulo3"));
    assert(!source.includes("import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls"));
    assert(api.finite_sharpness_reference.source===input.existing_control.git_blob);
  });
  test("Author88 record reproduces exactly on the preserved complete input",()=>{
    const runner=(new Function(input.author_verifier.text+";return verifySharpWidths;"))();
    const original=Object.fromEntries(Object.entries(input).filter(([k])=>!["author_verifier","author_result"].includes(k)));
    const result=runner(original),expected=JSON.parse(input.author_result.text);
    assert(same(result,expected)&&result.check_count===88);
    return{author_checks:88,exact_reproduction:true};
  });
  test("Review scope stays source-only with zero native/provider/ref/census actions",()=>{
    assert(Object.values(input.actions).every(x=>x===0));
    assert(inverse.native_actions===0&&inverse.provider_actions===0&&inverse.ref_actions===0);
    assert(source.includes("SOURCE_ONLY_NATIVE_PENDING")&&api.native_status);
  });
  return {
    schema:"p196-sharp-widths-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
    checks,check_count:checks.length,source:input.source.git_blob,api:input.api.git_blob,
    full_types:input.types.git_blob,imported_audit:input.audit.git_blob,inverse:input.inverse.git_blob,
    full_explicit_arguments:p.args.length,retained_result_exact:true,
    fixed_centre_cases:cases,case_count:cases.length,
    source_creations:4,source_append_stages:4,header_stages:2,
    source_corrections:[],actions:{lean:0,python:0,provider:0,archive:0,ref:0,census:0},
    limitations:["Independent mathematical/source/API/inverse review and seven prescribed arithmetic cases only.","No Lean elaboration or kernel acceptance claim.","No actual196 age or occurrence theorem reviewed here.","Existing finite sharpness source is cited without repeating its trajectory calculation."]
  };
}
