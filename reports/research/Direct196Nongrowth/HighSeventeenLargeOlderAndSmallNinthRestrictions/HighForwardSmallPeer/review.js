"use strict";
function review(I){
 const H=new Function(I.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(I.parser+";return {decl,compact,prop,spine,project};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[];const C=(name,ok,evidence)=>{if(!ok)throw Error(name);checks.push({name,pass:true,evidence:evidence===undefined?null:evidence});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), cmp=P.compact;
 const block=(s,m)=>{const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();};
 for(const group of[I.targets,I.dependencies])for(const [k,f]of Object.entries(group))C("complete pin "+k,eq(pin(f.raw),f.pin),f.pin);
 const s=I.targets.small.raw,a=I.targets.small_audit.raw,r0=I.targets.small_r0.raw;
 const f=I.targets.forward.raw,fa=I.targets.forward_audit.raw;
 C("one exact normalization inverse",s.replace(I.repair.insertion,"")===r0&&s.split(I.repair.insertion).length===2,I.repair);
 for(const z of[s,f])for(const opt of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])C("unchanged option "+pin(z).git_blob+" "+opt,z.includes(opt));
 for(const z of[s,f,a,fa])C("no proof bypass "+pin(z).git_blob,!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(z));
 const specs=[
  [s,a,"P196.Direct196Nongrowth.OlderSmallMatchedEighth",["nongrowing_zero_low_one_back_output_bound","older_small_matched_eighth_restrictions"],[10,25],JSON.parse(I.targets.small_metadata.raw)],
  [f,fa,"P196.Direct196Nongrowth.HighSeventeenZeroFollowingProfiles",["high_seventeen_zero_following_profiles"],[28],JSON.parse(I.targets.forward_metadata.raw)]
 ];
 const publics=[];
 for(const[src,aud,ns,names,arities,meta]of specs){
  C("public declaration count "+ns,(src.match(/^theorem /gm)||[]).length===names.length);
  C("audit example count "+ns,(aud.match(/^example\b/gm)||[]).length===names.length);
  C("source/audit metadata pins "+ns,eq(meta.source,pin(src))&&eq(meta.audit,pin(aud)));
  let from=0;
  for(let i=0;i<names.length;i++){
   const d=P.decl(src,"theorem "+names[i]),ad=P.decl(aud,"example",from);from=ad.start+7;
   C("arity "+names[i],d.names.length===arities[i],d.names);
   C("complete literal domain "+names[i],cmp(d.domain)===cmp(ad.domain),d.domain);
   C("complete literal result "+names[i],cmp(d.result)===cmp(ad.result),d.result);
   C("ordered complete exact audit application "+names[i],cmp(ad.body)===cmp("by\nexact "+ns+"."+names[i]+" "+d.names.join(" ")));
   C("metadata complete header "+names[i],cmp(meta.endpoints[i].header)===cmp(d.header)&&eq(meta.endpoints[i].arguments,d.names)&&meta.endpoints[i].arity===d.names.length);
   C("single axiom audit "+names[i],aud.split("#print axioms "+ns+"."+names[i]).length===2);
   publics.push({module:ns,name:names[i],arity:d.names.length,domain:d.domain,result:d.result});
  }
 }
 for(const name of["back_bit","back_step","growing_balance","nongrowing_balance"]){
  const donor=block(I.dependencies.adjacent.raw,"private theorem "+name);
  for(const[target,z]of[["small",s],["forward",f]])C("literal private helper "+target+" "+name,block(z,"private theorem "+name)===donor,pin(donor));
 }
 const fd=I.dependencies.foundation.raw;
 for(const name of["carry_bounded","folded_carry_transition","next_column_overflow_interior","next_column_no_overflow","column_equation","output_bounded"])
  C("accepted public Foundation API "+name,new RegExp("(?:theorem|def)\\s+"+name+"\\b").test(fd));
 const parent=P.decl(I.dependencies.high.raw,"theorem high_matched_seventeen_following_zero"),d=P.decl(f,"theorem high_seventeen_zero_following_profiles");
 C("whole27 domain with branch equality only",cmp(d.domain.replace("(hSeventeen : f 7=17)",""))===cmp(parent.domain));
 C("whole27 ordered application",cmp(d.body).includes(cmp("GroupThreeHighMatchedFollowing.high_matched_seventeen_following_zero "+parent.names.join(" "))));
 C("whole result exact F8 projection",d.body.includes("hWhole.2 hSeventeen"));
 C("whole result exact older bound projection",d.body.includes("hWhole.1.1"));
 C("forward complete three result alternatives",P.prop(d.result).right.kind==="or"&&P.prop(d.result).right.right.kind==="or");
 const names=P.spine(P.prop(d.result).right.left).map(x=>cmp(x.raw));
 C("nine arm all13 fields",names.length===13,names);
 const dSmall=P.decl(s,"theorem older_small_matched_eighth_restrictions");
 for(const id of["hW8Eq","hW9Eq","hV8Eq","hV9Eq","hS8Eq","hS9Eq","hX9Eq","hXOut9","hW9Bound"])
  C("small explicit numeral normalization "+id,new RegExp("change[\\s\\S]*? at "+id+"\\b").test(dSmall.body));
 for(const row of["M","K","J","C","B"])for(const i of[8,9]){
  const id="h"+row+i+"Eq";C("forward normalized balance "+id,new RegExp("change[\\s\\S]*? at "+id+"\\b").test(d.body));
 }
 for(const token of["hM8Nine","13≤f 9","f 9≤16","m 9=18","backCarry b (N+1) 9=1"])
  C("retained correlated field "+token,d.result.includes(token)||d.body.includes(token));
 // Independent local scalar implication checks, factored by the actual source proof.
 // These are not the saved whole-frame producer or a reconstruction of its382 records.
 const bit=[0,1],ng=(q,l,r)=>({low:Math.floor((q+l)/10),back:Math.floor((q+r)/10),out:(q+l)%10+(q+r)%10});
 const arithmetic={};
 let offsetRows=0;
 for(let b=1;b<=8;b++)for(let x=0;x<=18;x++)for(const l of bit)for(const r of bit)for(const r1 of bit){
  if(x!==b+10*l-r||Math.floor((x+r1)/10)!==r)continue;
  offsetRows++;C("matched offset scalar "+[b,x,l,r,r1],l===r&&x===b+9*r);
 }
 arithmetic.matched_offset_rows=offsetRows;
 const boundRows=[];
 for(let q=0;q<=18;q++)for(const r of bit){const z=ng(q,0,r);if(z.back!==1)continue;C("NG low0 back1 bound "+[q,r],z.out<=17);boundRows.push({q,r,out:z.out});}
 arithmetic.nongrowing_bound=boundRows;
 const step8=[];
 for(let w=0;w<=18;w++)for(const bw of bit)for(const bv of bit)for(const bs of bit){
  const zw=ng(w,0,bw);if(zw.back!==0||zw.out>18)continue;
  const v=zw.out,zv=ng(v,1,bv);if(zv.back!==1||zv.out>18)continue;
  const ss=zv.out,zs=ng(ss,0,bs);if(zs.back!==0)continue;
  if(zs.out!==9&&zs.out!==18)continue;
  const expected=zs.out===9?[5,11,4,1,1,1]:[7,14,9,0,0,0];
  C("small8 correlated inverse "+[w,bw,bv,bs],eq([w,v,ss,bw,bv,bs],expected)&&eq([zw.low,zv.low,zs.low],[0,1,0]));
  step8.push({m:zs.out,w,v,s:ss,backs:[bw,bv,bs]});
 }
 C("both small8 cases witnessed",step8.length===2);
 arithmetic.small_eighth=step8;
 const step9={m9:[],m18:[]};
 for(const branch of[9,18])for(let w=0;w<=18;w++)for(const bw of bit)for(const bv of bit)for(const bs of bit){
  if(branch===9&&w>13||branch===18&&w<4)continue;
  const desired=branch===9?1:0,zw=ng(w,0,bw);
  if(zw.back!==desired||zw.out>18)continue;
  const v=zw.out,zv=ng(v,1,bv);if(zv.back!==desired||zv.out>18)continue;
  const ss=zv.out,zs=ng(ss,0,bs);if(zs.back!==desired)continue;
  const row={w,v,s:ss,m:zs.out,back10:[bw,bv,bs]};step9[branch===9?"m9":"m18"].push(row);
 }
 C("M8nine no compatible next column",step9.m9.length===0,step9.m9);
 C("M8eighteen next column exists",step9.m18.length>0);
 for(const row of step9.m18)C("M8eighteen complete ninth consequence "+JSON.stringify(row),row.w===4&&row.v===9&&row.s===9&&row.m===18);
 arithmetic.small_ninth=step9;
 // Forward eighth inverse is decomposed into four separate one-column implications.
 const local=[];
 for(let b=0;b<=18;b++)for(const r of bit){const z=ng(b,1,r);if(z.back===1&&z.out===0){C("F8zero B8 nine "+[b,r],b===9&&r===1&&z.low===1);local.push(["B",b,r]);}}
 for(let c=1;c<=16;c++)for(const r of bit){const z=ng(c,0,r);if(z.back===1&&z.out===9){C("C8 two exact cases "+[c,r],[9,14].includes(c)&&r===1);local.push(["C",c,r]);}}
 for(let j=0;j<=18;j++)for(const r of bit){const z=ng(j,1,r);if(z.back!==0||![9,14].includes(z.out))continue;C("J8 correlated inversion "+[j,r,z.out],z.out===9?(j===4||j===9):j===6);local.push(["J",j,r,z.out]);}
 for(let k=9;k<=13;k++)for(const r of bit){const z=ng(k,0,r);if(z.back!==1||![4,6,9].includes(z.out))continue;C("K8 three exact cases "+[k,r,z.out],(k===9&&z.out===9)||(k===12&&z.out===4)||(k===13&&z.out===6));local.push(["K",k,r,z.out]);}
 arithmetic.forward_eighth_factored=local;
 const matched={9:[],12:[],13:[]};
 for(const h of bit)for(let m=0;m<=18;m++)for(const r of bit){
  const b=Math.floor((m+r)/10),l=Math.floor((m+h)/10),k=(m+h)%10+3+b-h;
  if(!(k in matched))continue;
  const row={h,m,back8:b,back9:r,low9:l,k};matched[k].push(row);
  C("growing eighth matched K"+k+" "+JSON.stringify(row),k===9?[6,15].includes(m):k===12?[9,18].includes(m):(h===0&&m===9&&b===1&&r===1));
 }
 arithmetic.forward_matched_eighth=matched;
 const middleNext=[];
 for(const row of matched[12])for(let m=0;m<=18;m++)for(const r of bit){
  if(Math.floor((m+r)/10)!==row.back9)continue;
  const k=(m+row.low9)%10+(row.m+row.back9)%10;
  C("K12 growing next lower "+JSON.stringify([row,m,r,k]),k>=8);
  if(k===9){C("K12 M9 and small conditional "+JSON.stringify([row,m,r]),[0,9].includes(m)&&(row.m!==9||(row.h===0&&m===0)));middleNext.push({prior:row,m9:m,r,k9:k});}
 }
 arithmetic.twelve_growing_ninth=middleNext;
 const k9forced=[];
 for(let k=8;k<=18;k++)for(const r of bit){const z=ng(k,1,r);if(z.back!==0||z.out>9)continue;C("K12 ninth NG forces nine "+[k,r,z.out],k===9&&z.out===9);k9forced.push([k,r,z.out]);}
 C("K12 ninth exists",k9forced.length>0);
 for(let b=16;b<=17;b++)for(const r of bit){const z=ng(b,1,r);C("F9 exact interval "+[b,r,z.out],z.out>=13&&z.out<=16);}
 const thirteenNext=[];
 for(const row of matched[13])for(let m=0;m<=18;m++)for(const r of bit){
  if(Math.floor((m+r)/10)!==row.back9)continue;
  const k=(m+row.low9)%10+(row.m+row.back9)%10;
  C("K13 growing next upper "+JSON.stringify([row,m,r,k]),k<=9);
  if(k===8){C("K13 final M9 eighteen "+[m,r],m===18);thirteenNext.push([m,r,k]);}
 }
 arithmetic.thirteen_growing_ninth=thirteenNext;
 for(let c=0;c<=18;c++)for(const r of bit){const z=ng(c,1,r);if(z.back!==1||z.out<9)continue;C("B9back1 implies C9>=14 "+[c,r,z.out],c>=14);}
 for(let j=0;j<=18;j++)for(const r of bit){const z=ng(j,0,r);if(z.back!==1||z.out<14)continue;C("C9>=14 implies J9>=17 "+[j,r,z.out],j>=17);}
 for(let k=0;k<=9;k++)for(const r of bit){const z=ng(k,1,r);if(z.back!==0||z.out<17)continue;C("J9>=17 and growing upper imply K9eight "+[k,r,z.out],k===8);}
 return {schema:"p196-older-small-and-high-seventeen-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:I.findings.length},targets:Object.fromEntries(Object.entries(I.targets).map(([k,v])=>[k,v.pin])),dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,{role:v.role,pin:v.pin}])),publics,checks,arithmetic,findings:I.findings.map(([topic,finding])=>({topic,finding})),repair:I.repair,reused_reviews:I.reused_reviews,performed:{independent_local_scalar_implications:true,author_builder_runs:0,saved382_replays:0,old_producer_runs:0,whole_frame_census_runs:0,native:0,host:0,ref_mutations:0}};
}
return review;