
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




function scanHeader(header) {
 const start=/^theorem\s+([A-Za-z0-9_']+)/.exec(header); if(!start)throw Error("theorem header");
 let p=start[0].length; const args=[];
 while(p<header.length){
  while(/\s/.test(header[p]||"")&&p<header.length)p++;
  if(header[p]===":")return {short_name:start[1],argument_order:args,result:header.slice(p+1).trim()};
  if(header[p]!=="(")throw Error("Unexpected binder "+header.slice(p,p+30));
  const begin=p++;let depth=1,colon=-1;
  while(p<header.length&&depth){const ch=header[p];if(ch==="(")depth++;else if(ch===")")depth--;else if(ch===":"&&depth===1&&colon<0)colon=p;p++;}
  if(depth||colon<0)throw Error("Unclosed binder");
  const names=header.slice(begin+1,colon).trim().split(/\s+/);if(names.some(x=>!/[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("binder names");
  args.push(...names);
 }
 throw Error("No result");
}
function stripLeanComments(src){
 let out="",p=0,depth=0,inStr=false;
 while(p<src.length){
  if(depth){if(src.slice(p,p+2)==="/-"){depth++;p+=2;}else if(src.slice(p,p+2)==="-/"){depth--;p+=2;}else{if(src[p]==="\n")out+="\n";p++;}continue;}
  if(!inStr&&src.slice(p,p+2)==="/-"){depth=1;p+=2;continue;}
  if(!inStr&&src.slice(p,p+2)==="--"){while(p<src.length&&src[p]!=="\n")p++;continue;}
  const ch=src[p++];out+=ch;if(ch==='"'&&src[p-2]!=="\\")inStr=!inStr;
 }if(depth)throw Error("Unclosed comment");return out;
}
function fullHeader(src,shortName) {
 const rx=new RegExp("^theorem "+shortName+"(?=\\s|:)","m");const m=rx.exec(src);if(!m)throw Error("Missing "+shortName);
 const end=src.indexOf(" := by",m.index);if(end<0)throw Error("No proof boundary "+shortName);
 return src.slice(m.index,end);
}
function valuesDeep(value){if(typeof value==="string")return[value];if(value&&typeof value==="object")return Object.values(value).flatMap(valuesDeep);return[];}
function occurrences(s,q){if(!q)throw Error("empty needle");return s.split(q).length-1;}


function verifyPrescribedCenterRecords(data) {
  const require = (condition,message) => { if (!condition) throw new Error(message); };
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  require(data.surviving_cases === 72 && data.survivors.length === 72,
    "The exact supplied survivor record count changed.");
  const counts=[0,0,0,0], records=[];
  for (const [ordinal,row] of data.survivors.entries()) {
    const v=row.initial, steps=row.steps;
    require(v.length===13 && steps.length===4 && equal(row.widths,[13,14,14,14,14]),
      "Fixed widths or edge count changed at "+ordinal);
    require(equal(v,steps[0].input) && equal(row.final_prefix.slice(0,4),[10,4,18,9]),
      "Initial/final binding differs at "+ordinal);
    for (let edge=0;edge<4;edge++) {
      const s=steps[edge], q=s.input, k=s.carry, L=q.length;
      require(k.length===L+1 && k[0]===0,"Carry boundary differs at "+ordinal+"/"+edge);
      require(q.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===q[L-1-i]),
        "Admissibility coefficient/symmetry differs at "+ordinal+"/"+edge);
      if (L%2===1) require(q[(L-1)/2]%2===0,"Centre parity differs.");
      require(k.every(x=>x===0||x===1),"Recorded carry is not a bit.");
      for (let i=0;i<L;i++)
        require(k[i+1]===Math.floor((q[i]+k[i])/10),
          "Recorded recurrence differs at "+ordinal+"/"+edge+"/"+i);
      require(k[L]===[1,0,0,0][edge],"Recorded clock differs.");
      if(edge<3) require(equal(s.output,steps[edge+1].input),
        "A complete recorded finite join differs.");
    }
    const [sv,sc,sb,sa]=steps, c=sc.input,b=sb.input,a=sa.input;
    const z=v[6]/2;
    require(Number.isInteger(z)&&z===row.parameters[5],"Prescribed half-centre differs.");
    require(v[0]===10 && [4,13].includes(v[1]) &&
      [5,14].includes(v[2]) && [5,14].includes(v[3]),
      "Retained head profile differs.");
    const cases=[
      v[4]===18&&v[5]===9&&z<=4,
      v[4]===9&&v[3]===5&&v[5]===0&&[4,8].includes(z),
      v[4]===18&&v[5]===0&&[4,8].includes(z),
      v[4]===18&&v[5]===9&&z===8
    ];
    require(cases.filter(Boolean).length===1,"Shape alternatives not unique at "+ordinal);
    const branch=cases.findIndex(Boolean);
    counts[branch]++;
    if(c[5]===8) {
      require(branch===0 && sv.carry[6]===1 && sv.carry[7]===0 && v[6]<=8,
        "The c5=8 centre implication differs.");
    } else {
      require(c[5]===9 && [7,8].includes(c[6]),"The c5=9 centre window differs.");
      require(c[7]===c[6]&&b[7]===b[6]&&a[7]===a[6],
        "The actual width14 centre symmetries differ.");
      require(sc.carry[6]===1&&sb.carry[6]===0&&sa.carry[6]===0 &&
        sc.carry[8]===0&&sb.carry[8]===1&&sa.carry[8]===1,
        "The retained low6/high8 cuts differ.");
      require(sc.carry[7]===0&&sb.carry[7]===1 &&
        b[6]===2*c[6]+1&&a[6]+19===2*b[6],
        "The two exact nongrowing centre equations differ.");
      require(c[6]===(v[6]+sv.carry[6])%10+(v[5]+sv.carry[7])%10,
        "The growing13 centre emission differs.");
      if(v[5]===0) {
        require(sv.carry[6]===0&&sv.carry[7]===Math.floor(v[6]/10) &&
          c[6]===v[6]%10+Math.floor(v[6]/10)&&[4,8].includes(z),
          "The zero delayed-centre implication differs.");
      } else {
        require(v[5]===9&&sv.carry[6]===1&&sv.carry[7]===1&&z===8,
          "The nine delayed-centre implication differs.");
      }
    }
    records.push({ordinal,parameters:row.parameters,shape_alternative:branch+1,
      half_centre:z,c5:c[5],c6:c[6],b6:b[6],a6:a[6]});
  }
  require(equal(counts,[40,8,16,8]),"The supplied-record partition changed.");
  return {
    schema:"p196-width-thirteen-prescribed-centre-checks-v1",
    status:"PASS_EXISTING_RECORDS_ONLY_NO_CENSUS_REGENERATION",
    input_data_git_blob:"151616fa1fb20618936f8092495536e74a7e421a",
    supplied_survivor_records:72,
    shape_alternative_counts:counts,
    checked_recorded_edges:288,
    generation_function_invocations:0,
    new_coefficient_candidates:0,
    residue_identities_authored_or_checked:0,
    actual196_orbit_scans:0,
    native_invocations:0,
    records
  };
}

function verifyWidthThirteenShape(input) {
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,condition,details=null) {
    if(!condition) throw new Error(name);
    checks.push({name,status:"PASS",...(details===null?{}:{details})});
  }
  const f=input.files,d=input.dependencies,e=input.exact_expected;
  const source=f.source.content,api=JSON.parse(f.api.content),types=JSON.parse(f.types.content);
  const audit=f.audit.content,inverse=JSON.parse(input.complete_inverse.content);
  for(const [role,record] of Object.entries(f))
    check("Complete "+role+" byte identity",gitBlob(record.content)===record.git_blob&&
      utf8(record.content).length===record.utf8_bytes,{git_blob:record.git_blob});
  for(const [role,record] of Object.entries(d))
    check("Actual dependency "+role+" byte identity",gitBlob(record.content)===record.git_blob&&
      utf8(record.content).length===record.utf8_bytes);
  for(const [role,record] of Object.entries(input.prescribed_records))
    check("Prescribed "+role+" byte identity",gitBlob(record.content)===record.git_blob&&
      utf8(record.content).length===record.utf8_bytes);
  check("Complete inverse byte identity",gitBlob(input.complete_inverse.content)===
    input.complete_inverse.git_blob);
  const header=fullHeader(source,e.endpoint), parsed=scanHeader(header);
  const parentHeader=fullHeader(d.parent.content,e.parent_endpoint),parentParsed=scanHeader(parentHeader);
  const fq=e.module+"."+e.endpoint;
  check("One selected public theorem",same([...stripLeanComments(source).matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]),[e.endpoint]));
  check("Exact namespace",source.includes("namespace "+e.module+"\n")&&source.endsWith("end "+e.module+"\n"));
  check("Exact two direct imports",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),e.imports));
  check("Full24 physical argument order",same(parsed.argument_order,e.arguments)&&e.arguments.length===24);
  check("Full23 parent argument order",same(parentParsed.argument_order,e.parent_arguments)&&same(parsed.argument_order.slice(0,23),parentParsed.argument_order));
  check("Sole added caller V=13",same(api.new_caller_premises,[{name:"hV",type:"V = 13"}])&&
    header.includes("(hV : V = 13) :")&&same(types.new_caller_premises,api.new_caller_premises));
  check("API and type headers exact",api.endpoints.length===1&&types.endpoints.length===1&&
    api.endpoints[0].full_public_type===header&&types.endpoints[0].full_public_type===header&&
    api.endpoints[0].explicit_argument_count===24&&types.endpoints[0].explicit_argument_count===24&&
    same(api.endpoints[0].argument_order,e.arguments)&&same(types.endpoints[0].argument_order,e.arguments));
  check("Metadata identities exact",api.source_git_blob===f.source.git_blob&&types.source_git_blob===f.source.git_blob&&
    api.full_types_git_blob===f.types.git_blob&&api.full_imported_audit_git_blob===f.audit.git_blob&&
    api.endpoints[0].name===fq&&types.endpoints[0].name===fq);
  check("Nonempty complete support definition",typeof e.definition==="string"&&e.definition.trim().length>0&&
    source.split(e.definition).length===2&&api.full_support_definitions.WidthThirteenCenterShape===e.definition&&
    types.full_support_definitions.WidthThirteenCenterShape===e.definition);
  check("Complete parent result retained literally",api.full_parent_public_type===parentHeader&&
    api.retained_parent_result===parentParsed.result&&types.retained_parent_result===parentParsed.result&&
    parsed.result==="("+parentParsed.result+") ∧\n    C = 14 ∧ B = 14 ∧ A = 14 ∧ WidthThirteenCenterShape v");
  check("Same complete parent invocation once",
    source.split("have hAll := "+e.parent_endpoint).length===2&&
    source.includes("v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3\n  have hRetained := hAll"));
  check("Final constructor binds whole retained result",
    source.includes("exact ⟨hRetained, hC14, hB14, hA14, hShape⟩"));
  check("Full imported example boundary",audit.split(header.replace(/^theorem\s+\S+/,"example")+" := by").length===2);
  check("Full imported theorem application",
    audit.includes("exact "+fq+" "+e.arguments.join(" ")+"\n")&&
    audit.includes("#check @"+fq+"\n"));
  check("Exactly one full source axiom audit",same([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[e.endpoint]));
  check("Two ordinary private helpers",same([...source.matchAll(/^private theorem\s+(\S+)/gm)].map(m=>m[1]),
    ["fourteen_middle_window","thirteen_middle_emission"]));
  check("Options preserved exactly",same(source.match(/^set_option .+$/gm),d.parent.content.match(/^set_option .+$/gm)));
  check("No unsafe or incomplete proof mechanisms",!/\b(?:sorry|admit|axiom|native_decide|unsafe|elab|by_contra)\b/.test(stripLeanComments(source)));
  const foundationNames=["Admissible","carry","carry_bounded","folded_delay_update","folded_emission_overflow","next_column_no_overflow"];
  check("All six public Foundation declarations physically present",foundationNames.every(n=>
    new RegExp("^(?:def|theorem) "+n+"\\b","m").test(d.foundation.content)));
  check("Same parent definitions physically present",d.parent.content.includes("def SixthColumnSplit ")&&
    d.parent.content.includes("def OldestSixthNine ")&&d.fifth.content.includes("def OldestFourteenFifth ")&&
    d.raw_return.content.includes("def FourIncomingReturn "));
  check("All three actual width14 symmetries normalized",["c","b","a"].every(q=>
    source.includes("change "+q+" 7 = "+q+" 6 at h"+q+"Sym")));
  check("All six explicit centre recurrences",["c","b","a"].every(q=>
    source.includes("carry "+q+" 7 = ("+q+" 6 + carry "+q+" 6) / 10 := rfl")&&
    source.includes("carry "+q+" 8 = ("+q+" 7 + carry "+q+" 7) / 10 := rfl")));
  check("All three centre coefficients and carries bounded",["c","b","a"].every(q=>
    source.includes("h"+q+".2.2.1 6 (by decide)")&&
    source.includes("carry_bounded "+q+" 14 h"+q+".2.2.1 7 (by decide)")));
  check("Two normalized NG centre emissions",source.includes(
    "nextColumns c 14 6 + 10 * (carry c 7 + carry c 8) =\n    2 * c 6 + carry c 6 + carry c 7")&&
    source.includes("nextColumns b 14 6 + 10 * (carry b 7 + carry b 8) =\n    2 * b 6 + carry b 6 + carry b 7"));
  check("Actual oldest growing centre indices",
    source.includes("folded_delay_update v 13 5 (by decide) hv.2.2.2.1")&&
    source.includes("change extended v 13 7 = (v 5 + carry v 7) % 10 at hd")&&
    source.includes("folded_emission_overflow v 13 6 (by decide) hG"));
  check("Derived widths use retained clock",
    source.includes("hVplus, hvG, hcNG")&&["C","B","A"].every(q=>
    source.includes("have h"+q+"14 : "+q+" = 14 := by omega")));
  check("Same oldest parity and coefficient bound",
    source.includes("hv13.2.2.2.2 6 (by decide) (by decide)")&&
    source.includes("have hTwice : v 6 = 2 * (v 6 / 2) := by omega")&&
    source.includes("have hv6Bound : v 6 ≤ 18 := hv13.2.2.1 6 (by decide)"));
  check("All three actual finite joins used at6",source.includes("using hcb 6 (by omega)")&&
    source.includes("using hba 6 (by omega)")&&source.includes("using hvc 6 (by omega)"));
  check("Eight branch uses actual high7=0",source.includes(
    "have hv7 : carry v 7 = 0 := by\n        simpa only [hV, Nat.reduceSub] using hvh6")&&
    source.includes("have hz4 : v 6 / 2 ≤ 4 := by omega"));
  check("Nine branch normalizes all three high8 cuts",["c","b","a"].every(q=>
    source.includes("simpa only [h"+q.toUpperCase()+"14, Nat.reduceSub] using h"+q+"h6")));
  check("Zero delayed branch uses exact quotient",
    source.includes("rw [hv5, hvl6, hv7eq] at he6")&&
    source.includes("rw [Nat.mod_eq_of_lt hQuotientBound] at he6")&&
    source.includes("have hz : v 6 / 2 = 4 ∨ v 6 / 2 = 8 := by"));
  check("Nine delayed branch uses actual high7=1",
    source.includes("have hv7 : carry v 7 = 1 := by")&&
    source.includes("change c 6 = (v 6 + 1) % 10 at he6")&&
    source.includes("have hz8 : v 6 / 2 = 8 := by"));
  check("Oldest9 versus18 correlation retained",
    source.includes("Or.inl ⟨hv4, hv3, hv5, hz⟩")&&
    source.includes("Or.inr (Or.inl ⟨hv4, hv5, hz⟩)")&&
    source.includes("Or.inr (Or.inr (Or.inr ⟨hv4, hv5, hz8⟩))"));
  let verifiedStages=0;
  function verifyStage(stage) {
    check("Inverse stage "+stage.label,
      gitBlob(stage.full_before)===stage.before_git_blob&&
      gitBlob(stage.full_after)===stage.after_git_blob&&
      utf8(stage.full_before).length===stage.before_utf8_bytes&&
      utf8(stage.full_after).length===stage.after_utf8_bytes);
    let text=stage.full_before;
    for(const r of stage.replacements) {
      if(text.slice(r.start_utf16,r.start_utf16+r.before.length)!==r.before)throw new Error("Forward span");
      text=text.slice(0,r.start_utf16)+r.after+text.slice(r.start_utf16+r.before.length);
    }
    if(text!==stage.full_after)throw new Error("Forward entire file");
    for(const r of [...stage.replacements].reverse()) {
      if(text.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)throw new Error("Inverse span");
      text=text.slice(0,r.start_utf16)+r.before+text.slice(r.start_utf16+r.after.length);
    }
    if(text!==stage.full_before)throw new Error("Inverse entire file");
    verifiedStages++;
  }
  check("Four complete creation files",inverse.files.length===4&&
    inverse.files.every(x=>f[x.role]&&x.selected_git_blob===f[x.role].git_blob&&
      x.stages.length===1&&x.stages[0].full_before===""&&x.stages[0].full_after===f[x.role].content));
  for(const file of inverse.files) for(const stage of file.stages)verifyStage(stage);
  const hs=inverse.public_header_correspondence.stages;
  check("Three exact public header stages",hs.length===3&&hs[0].full_before===parentHeader&&
    hs[2].full_after===header&&hs.every((s,i)=>i===0||s.full_before===hs[i-1].full_after));
  for(const stage of hs)verifyStage(stage);
  check("Historical source bodies unmodified",inverse.historical_source_mutations===0&&
    inverse.options_changed_from_parent===false&&inverse.native_invocations===0);
  check("Root generation program explicitly not executed",input.prescribed_records.code.execute===false);
  const recorded=verifyPrescribedCenterRecords(JSON.parse(input.prescribed_records.data.content));
  check("All72 supplied centre cases and four correlated branches",recorded.supplied_survivor_records===72&&
    same(recorded.shape_alternative_counts,e.existing_record_branch_counts));
  check("No census/residue/native or runtime claim",same(input.scope,
    {new_search:0,census_regeneration:0,residue_computation:0,native:0,provider:0,ref:0})&&
    api.status==="SOURCE_ONLY_NATIVE_PENDING"&&types.status==="SOURCE_ONLY_NATIVE_PENDING"&&api.native_status==="PENDING");
  return {
    schema:"p196-width-thirteen-centre-shape-author-checks-v1",
    status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
    source_git_blob:f.source.git_blob,
    check_count:checks.length,
    checks,
    complete_creation_files:4,
    verified_complete_stages:verifiedStages,
    source_public_arguments:24,
    retained_parent_arguments:23,
    added_caller_premises:1,
    supplied_record_checks:recorded,
    mathematical_scope:"Analytic SAME-row centre consequences; source/API/inverse checks and read-only prescribed records. No compiled proof or all-time orbit claim.",
    native_invocations:0,provider_acquisitions:0,ref_mutations:0,
    original_record_generation_invocations:0
  };
}
