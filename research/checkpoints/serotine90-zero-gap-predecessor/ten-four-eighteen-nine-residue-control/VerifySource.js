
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



function verifyResidueControl(input){
 const checks=[];const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=input.files.source,a=JSON.parse(input.files.api),t=JSON.parse(input.files.types),au=input.files.audit,d=JSON.parse(input.data);
 const expected={source:"fdccde6b4608ded9e9ddb1a74d24e1dabd8c0109",api:"b8a737f67f5f357b5f6492495f3832dbfc2f9717",types:"409eff46123bd4fe69ac97593e2d5dd23126ffa3",audit:"4a16425957bef406aed3e7121bc90a366e2d03aa"};
 for(const[k,v]of Object.entries(expected))check("Exact "+k+" body",gitBlob(input.files[k])===v);
 check("Exact accepted Foundation",gitBlob(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("Exact source-reviewed helper donor",gitBlob(input.donor)==="10c43612104c212b8f13d577a6d68b7f6c7e110a");
 check("Only Foundation imported",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 const e=a.endpoints[0],header=e.full_public_type;
 check("Single full closed endpoint",a.endpoints.length===1&&e.explicit_argument_count===0&&e.argument_order.length===0&&(s.match(/^theorem /gm)||[]).length===1&&s.includes(header+" := by"));
 check("Exact full33 statement in source/API/types",a.result_field_count===33&&a.result_fields.length===33&&header==="theorem "+e.short_name+" :\n    "+a.result_fields.join(" ∧\n    ")&&eq(t.full_public_types,[header])&&eq(t.result_field_counts,[33])&&eq(t.explicit_argument_counts,[0]));
 check("All six definitions retained",Object.keys(a.full_support_definitions).length===6&&eq(a.full_support_definitions,t.full_support_definitions)&&Object.values(a.full_support_definitions).every(x=>s.includes(x)));
 check("Full imported audit uses no specialized arguments",au.includes(header.replace("theorem "+e.short_name,"example")+" := by")&&au.includes("exact "+e.name+"\n")&&au.includes("#check @"+e.name));
 const donorCanon=input.donor.slice(input.donor.indexOf("private theorem canonical_of_finite"),input.donor.indexOf("private theorem changed_canonical")).replaceAll("control","residue");
 const donorJoin=input.donor.slice(input.donor.indexOf("private theorem control_full_join"),input.donor.indexOf("private theorem changed_full_join")).replaceAll("control","residue");
 check("Canonical helpers copied exactly with declared renaming",s.includes(donorCanon)&&donorCanon.length===960);
 check("Full finite join helper copied exactly with declared renaming",s.includes(donorJoin)&&donorJoin.length>400);
 check("Finite representation, every digit and nonzero lead explicitly proved",s.includes("have hWidth : ∀ t : Fin 5")&&s.includes("have hDigits : ∀ t : Fin 5")&&s.includes("have hLead : ∀ t : Fin 5")&&s.includes("have hValue : ∀ t : Fin 5"));
 check("Admissibility and decimal widths reuse existing APIs",s.includes("exact NormalizationBridge.canonical_admissible")&&s.includes("exact DecimalQuantitativeMass.decimalLength_of_canonical"));
 check("Exact fixed arithmetic and data identities",gitBlob(input.arithmetic)==="bde331c7c5e4da222b48581f04cdf05fefed5968"&&gitBlob(input.data)==="ac4f8108a2486c64624c945f5ca5ed0a95b4b4d4");
 const recomputed=(new Function("return "+input.arithmetic))()();
 check("Complete fixed arithmetic reproduced byte-exactly",JSON.stringify(recomputed,null,2)+"\n"===input.data);
 check("All reported fixed checks pass",Object.values(d.checks).every(x=>x===true)&&d.aligned_mod99===true);
 check("Single specified central007 construction",BigInt(d.seed)===100090n*10n**9n+7n*10n**6n+995549n&&d.seed==="100090007995549"&&d.unknown_state_searches===0);
 const ds=n=>Array.from(n.toString()).reverse().map(Number),rev=n=>BigInt(n.toString().split("").reverse().join(""));
 let actual=196n;for(let k=0;k<4;k++)actual+=rev(actual);
 for(let r=0;r<5;r++){
  const z=d.states[r],n=BigInt(z.n),digits=ds(n),pairs=digits.map((v,i)=>v+digits[digits.length-1-i]),c=[0];for(const p of pairs)c.push(Math.floor((p+c[c.length-1])/10));
  check("Fixed row"+r+" full digits/pairs/carries",eq(digits,z.digits)&&eq(pairs,z.pairs)&&eq(c,z.carry)&&z.width===digits.length&&digits[digits.length-1]>0&&digits.every(x=>x<=9));
  check("Fixed row"+r+" all stated congruences",n%11n===0n&&n%3n!==0n&&n%99n===actual%99n&&actual.toString()===d.aligned_actual196_values[r]);
  if(r<4){const emitted=pairs.map((p,i)=>(p+c[i])%10);if(c[pairs.length])emitted.push(c[pairs.length]);check("Full numerical/digit transition"+r,n+rev(n)===BigInt(d.states[r+1].n)&&eq(emitted,d.states[r+1].digits));}
  if(r<4)actual+=rev(actual);
 }
 check("Final target and complete Sixth branch values",eq(d.states[4].pairs.slice(0,4),[10,4,18,9])&&eq(d.states.slice(0,4).map(z=>z.pairs[5]),[9,8,18,17])&&eq(d.states.slice(0,4).map(z=>z.carry[z.width-6]),[0,1,1,1]));
 check("Lean numeral tables agree with fixed input",d.states.every((z,i)=>s.includes("  | "+i+" => "+z.n)&&s.includes("    | "+i+" => [ "+z.digits.join(", ")+" ]")&&s.includes("    | "+i+" => [ "+z.pairs.join(", ")+" ]")));
 const plain=s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 check("No proof holes/custom axioms/native evaluator",! /\b(?:sorry|admit|native_decide|unsafe|run_tac)\b/.test(plain)&&! /^\s*(?:axiom|opaque)\b/m.test(plain));
 check("Ordinary finite evaluation and source axiom print retained",plain.includes("by decide")&&(plain.match(/^#print axioms /gm)||[]).length===1);
 check("Four complete creation inverses",input.inverse.stages.length===4&&input.inverse.stages.every(z=>z.before_git_blob===gitBlob("")&&z.before_utf8_bytes===0&&z.after_git_blob===gitBlob(input.files[z.role])&&z.after_utf8_bytes===utf8(input.files[z.role]).length&&z.edits.length===1&&z.edits[0].position===0&&z.edits[0].before===""&&z.edits[0].after===input.files[z.role]&&z.reverse_edits[0].before===input.files[z.role]&&z.reverse_edits[0].after===""));
 check("No actual196 membership asserted",d.actual196_occurrence_claim===false&&a.limitations.includes("No actual196 orbit membership")&&a.native_status==="PENDING");
 return {schema:"p196-residue-compatible104189-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,full_arguments:[0],result_fields:[33],fixed_seed:d.seed,fixed_numeric_rows:5,full_transitions:4,actual196_mod99_indices:[4,5,6,7,8],new_state_searches:0,compiler_invocations:0,accepted_replays:0,original_acquisitions:0};
}
