"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);



function verifyResidueControl(x){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass,detail={})=>{if(!pass)throw Error(name);checks.push({name,status:"PASS",...detail});};
 for(const [k,v]of Object.entries(x.files))ck("Input "+k,git(v.content)===v.git_blob&&utf8(v.content).length===v.bytes);
 const f=k=>x.files[k].content,s=f("source"),a=JSON.parse(f("api")),t=JSON.parse(f("types")),u=f("audit"),d=f("donor");
 const name="residue_compatible_four_step_ten_four_eighteen_nine_control",mod="P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineResidueControl";
 function decl(z,start){let i=z.indexOf(start);if(i<0)throw Error(start);let q=z.slice(i),m=/\n(?:private theorem |theorem |def |#print |end )/.exec(q);return(m?q.slice(0,m.index):q).trim();}
 const begin=s.indexOf("theorem "+name+" :"),end=s.indexOf(" := by",begin),header=s.slice(begin,end);
 ck("One closed exact public theorem",(s.match(/^theorem /gm)||[]).length===1&&a.endpoints.length===1&&a.endpoints[0].explicit_argument_count===0&&eq(a.endpoints[0].argument_order,[])&&a.endpoints[0].full_public_type===header&&a.source_git_blob===x.files.source.git_blob);
 ck("Public type and module",a.module===mod&&t.module===mod&&eq(t.full_public_types,[header])&&eq(t.explicit_argument_counts,[0])&&eq(t.result_field_counts,[33]));
 ck("Full imported example",u.slice(u.indexOf("example :"),u.indexOf(" := by"))==="example :"+header.slice(("theorem "+name+" :").length)&&u.includes("  exact "+mod+"."+name+"\n")&&(u.match(/^example/gm)||[]).length===1);
 ck("Sole Foundation import",eq(Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("Ordinary pending source",s.includes("SOURCE_ONLY_NATIVE_PENDING")&&!/^\s*(axiom|constant|unsafe|partial|elab|macro|run_cmd)\b/m.test(s)&&!/\b(sorry|admit|native_decide)\b/.test(s));
 ck("Unchanged ordinary resource options",eq(Array.from(s.matchAll(/^set_option (.+)$/gm),m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 2000000"]));
 const defs={};for(const n of ["residueValue","residueWidth","residueDigits","residueCoefficients","residueRow","residueClock"])defs[n]=decl(s,"def "+n);
 ck("Six literal support definitions",eq(defs,a.full_support_definitions)&&eq(defs,t.full_support_definitions)&&(s.match(/^def /gm)||[]).length===6);
 for(const [old,now]of [["canonical_of_finite","canonical_of_finite"],["control_canonical","residue_canonical"],["control_full_join","residue_full_join"]])ck("Copied helper "+now,decl(d,"private theorem "+old).replaceAll("control","residue")===decl(s,"private theorem "+now));

 function splitTop(z,sep){let dep=0,p=0,out=[];for(let i=0;i<z.length;i++){if("([{⟨".includes(z[i]))dep++;if(")]}⟩".includes(z[i]))dep--;if(dep===0&&z[i]===sep){out.push(z.slice(p,i).trim());p=i+1;}}if(dep!==0)throw Error("Unbalanced");out.push(z.slice(p).trim());return out;}
 const fields=splitTop(header.slice(header.indexOf(" :")+2).trim(),"∧");
 ck("Complete 33 field order",fields.length===33&&eq(fields,a.result_fields)&&a.result_field_count===33);
 const ps=s.indexOf("  exact ⟨",end),pe=s.indexOf("⟩\n\n#print axioms",ps),terms=splitTop(s.slice(ps+9,pe),",");
 ck("Complete proof constructor",terms.length===33&&terms[5]==="by exact residue_canonical"&&terms[6].includes("NormalizationBridge.canonical_admissible")&&terms[7].includes("DecimalQuantitativeMass.decimalLength_of_canonical")&&terms[12]==="by exact residue_full_join"&&terms.every((v,i)=>[5,6,7,12].includes(i)||v==="by decide"));
 ck("Single correct axiom audit",eq(Array.from(s.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[name]));
 ck("Actual public Foundation contracts",f("foundation").includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)")&&f("foundation").includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L"));
 function ds(n){const out=[];do{out.push(Number(n%10n));n/=10n;}while(n>0n);return out;}
 function rev(n){let r=0n;while(n>0n){r=r*10n+n%10n;n/=10n;}return r;}
 const value=d=>d.reduce((n,a,i)=>n+BigInt(a)*10n**BigInt(i),0n);
 const ns=[100090007995549n];for(let i=0;i<4;i++)ns.push(ns[i]+rev(ns[i]));
 const rows=ns.map((n,i)=>{const digits=ds(n),width=digits.length,pairs=digits.map((a,j)=>a+digits[width-1-j]),carry=[0];for(const a of pairs)carry.push(Math.floor((a+carry.at(-1))/10));const nextDigits=pairs.map((a,j)=>(a+carry[j])%10);if(carry[width])nextDigits.push(carry[width]);return{n:n.toString(),width,digits,pairs,carry,nextDigits,nextPairs:nextDigits.map((a,j)=>a+nextDigits[nextDigits.length-1-j]),mod3:Number(n%3n),mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n)};});
 const parse=z=>Array.from(z.matchAll(/\| ([0-4]) => (\[[^\n]*\])/g),m=>JSON.parse(m[2]));
 const dl=parse(defs.residueDigits),ql=parse(defs.residueCoefficients),nl=Array.from(defs.residueValue.matchAll(/\| ([0-4]) => (\d+)/g),m=>m[2]);
 ck("Every literal value digit and paired coefficient",eq(rows.map(r=>r.n),nl)&&eq(rows.map(r=>r.digits),dl)&&eq(rows.map(r=>r.pairs),ql),{digits:79,coefficients:79});
 ck("Literal width clock and domain",defs.residueWidth==="def residueWidth (r : Nat) : Nat := if r = 0 then 15 else 16"&&defs.residueClock==="def residueClock (r : Nat) : Nat := if r = 0 then 1 else 0"&&defs.residueValue.endsWith("| _ => 0")&&defs.residueDigits.endsWith("| _ => []\n  ds.getD i 0")&&defs.residueCoefficients.endsWith("| _ => []\n  ds.getD i 0"));
 const actual=[196n];for(let i=0;i<8;i++)actual.push(actual[i]+rev(actual[i]));const aligned=actual.slice(4);
 const nsLiteral=["100090007995549","1045689708085550","1601497787950951","3192095665892012","5295081331794925"];
 const predicates=[
 ...nsLiteral.map((n,i)=>rows[i].n===n),
 rows.every(r=>r.width>0&&r.digits.every(a=>a<=9)&&r.digits.at(-1)>0&&value(r.digits)===BigInt(r.n)),
 rows.every(r=>r.width>0&&r.pairs[0]>0&&r.pairs.every((a,i)=>a<=18&&a===r.pairs[r.width-1-i]&&(i!==r.width-1-i||a%2===0))),
 rows.every(r=>BigInt(r.n)>=10n**BigInt(r.width-1)&&BigInt(r.n)<10n**BigInt(r.width)),
 rows.every((r,i)=>BigInt(r.n)===ns[i]),
 rows.slice(0,4).every((r,i)=>BigInt(r.n)+rev(BigInt(r.n))===BigInt(rows[i+1].n)),
 eq(rows.map(r=>r.pairs),ql),
 rows.slice(0,4).every((r,i)=>r.width+(r.carry[r.width]===0?0:1)===rows[i+1].width),
 rows.slice(0,4).every((r,i)=>eq(r.nextPairs,rows[i+1].pairs)),
 rows.slice(0,4).every((r,i)=>r.carry[r.width]===(i===0?1:0)),
 rows[0].width===15,rows.slice(1).every(r=>r.width===16),
 rows[4].pairs[0]===10,rows[4].pairs[1]===4,rows[4].pairs[2]===18,rows[4].pairs[3]===9,
 rows[0].mod99===22,rows.every((r,i)=>BigInt(r.n)%99n===aligned[i]%99n),
 rows.every(r=>r.mod11===0),rows.every(r=>r.mod3!==0),
 rows[0].pairs[4]===18,rows[0].pairs[5]===9,rows[1].pairs[5]===8,rows[2].pairs[5]===18,rows[3].pairs[5]===17,
 rows[0].carry[rows[0].width-6]===0,rows[1].carry[rows[1].width-6]===1,rows[2].carry[rows[2].width-6]===1,rows[3].carry[rows[3].width-6]===1];
 ck("Field predicate alignment",predicates.length===fields.length);
 fields.forEach((statement,i)=>ck("Public field "+(i+1),predicates[i],{statement}));

 const data=JSON.parse(f("data")),projection={schema:"p196-specified-residue-compatible104189-control-v1",seed:rows[0].n,states:rows.map(r=>({n:r.n,width:r.width,digits:r.digits,pairs:r.pairs,carry:r.carry,mod3:r.mod3,mod9:r.mod9,mod11:r.mod11})),checks:{widths:eq(rows.map(r=>r.width),[15,16,16,16,16]),target_prefix:eq(rows[4].pairs.slice(0,4),[10,4,18,9]),all_mod11_zero:rows.every(r=>r.mod11===0),all_mod3_nonzero:rows.every(r=>r.mod3!==0),four_numeric_joins:predicates[9]},aligned_actual196_values:aligned.map(String),aligned_mod99:predicates[21],unknown_state_searches:0,actual196_occurrence_claim:false};
 ck("Whole supplied data independently reproduced",eq(projection,data),{canonical_rows:5,carry_boundaries:84,full_edge_coefficients:64});
 ck("Supplied one-seed arithmetic reproduces exact saved text",JSON.stringify(Function("return "+f("arithmetic"))()(),null,2)+"\n"===f("data"));
 const inv=JSON.parse(f("inverse"));
 ck("Complete inverse scope",inv.stages.length===4&&eq(inv.stages.map(v=>v.role),["source","api","types","audit"]));
 for(const stage of inv.stages){
   let after="",before=f(stage.role);
   for(const edit of stage.edits){if(after.slice(edit.position,edit.position+edit.before.length)!==edit.before)throw Error("Forward preimage");after=after.slice(0,edit.position)+edit.after+after.slice(edit.position+edit.before.length);}
   for(const edit of stage.reverse_edits){if(before.slice(edit.position,edit.position+edit.before.length)!==edit.before)throw Error("Reverse preimage");before=before.slice(0,edit.position)+edit.after+before.slice(edit.position+edit.before.length);}
   ck("Full creation and inverse "+stage.role,after===f(stage.role)&&before===""&&git(before)===stage.before_git_blob&&git(after)===stage.after_git_blob&&utf8(before).length===stage.before_utf8_bytes&&utf8(after).length===stage.after_utf8_bytes);
 }
 const ai=JSON.parse(f("authorInput"));
 ck("Author input full immutable body alignment",["source","api","types","audit"].every(k=>ai.files[k]===f(k))&&ai.foundation===f("foundation")&&ai.donor===f("donor")&&ai.arithmetic===f("arithmetic")&&ai.data===f("data")&&eq(ai.inverse,inv));
 const ar=Function(f("authorVerifier")+";return verifyResidueControl")()(ai);
 ck("Exact bounded author39 reproduction",ar.check_count===39&&JSON.stringify(ar,null,2)+"\n"===f("authorChecks"));
 ck("Helper donor and membership qualification",a.helper_provenance.donor_status==="SOURCE_REVIEWED_NATIVE_PENDING_NOT_IMPORTED"&&a.helper_provenance.donor_source===x.files.donor.git_blob&&a.limitations.includes("No actual196 orbit membership")&&a.native_status==="PENDING"&&data.actual196_occurrence_claim===false);
 return {schema:"p196-residue104189-independent-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,rows,
  numeric_edges:rows.slice(0,4).map((r,i)=>({from:r.n,reverse:rev(BigInt(r.n)).toString(),to:rows[i+1].n,clock:r.carry[r.width],source_width:r.width,target_width:rows[i+1].width,full_emitted_digits:r.nextDigits,full_next_columns:r.nextPairs})),
  aligned_actual196_values:aligned.map(String),aligned_mod99:aligned.map(n=>Number(n%99n)),explicit_arguments:0,result_fields:33,author_checks:39,
  qualifications:["Source-only independent review; no Lean compilation or kernel replay.","Only canonical numeral residues agree with actual196 at times4..8; no membership or nonmembership theorem is asserted.","The donor10c436 is copied pending source, not an accepted imported theorem.","One supplied seed only; no census, provider/archive/log/binary acquisition, native or reference action."]};
}
