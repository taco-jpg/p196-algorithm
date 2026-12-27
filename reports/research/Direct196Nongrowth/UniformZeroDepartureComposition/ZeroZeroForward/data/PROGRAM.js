"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];
function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
for(const [k,s]of Object.entries(input.contexts))ck("complete context "+k,JSON.stringify(pin(s))===JSON.stringify(input.context_pins[k]),pin(s));
const bits=(m,n)=>Array.from({length:n},(_,i)=>(m>>i)&1),reports=[];
for(let g=0;g<=1;g++){
 const rows6=[],rows7=[],rows8=[];
 for(let mask=0;mask<256;mask++){
  const inner=bits(mask,8),low6=[g,1,0,1,0,0,1],back6=[],low7=[],q=[0];
  const fixed=[null,0,1,0,1,null,null,1];let ok=true;
  for(let r=0;r<8;r++){
   if(q[r]<0||q[r]>18){ok=false;break;}
   back6[r]=Math.floor((q[r]+inner[r])/10);
   if(fixed[r]!==null&&back6[r]!==fixed[r]){ok=false;break;}
   if(r===7)break;
   low7[r]=Math.floor((q[r]+low6[r])/10);
   if(r===0){
    const prev=6+9*g,prevBack=Math.floor((prev+back6[r])/10);
    q[r+1]=q[r]+low6[r]+prev+back6[r]-10*(low7[r]+prevBack);
   }else if(r<=4){
    q[r+1]=2*q[r]+low6[r]+inner[r]-10*(low7[r]+back6[r]);
   }else{
    const prev=r===5?6:14,prevBack=Math.floor((prev+back6[r])/10);
    q[r+1]=q[r]+low6[r]+prev+back6[r]-10*(low7[r]+prevBack);
   }
  }
  if(!ok)continue;
  const six={g,q,low6,low7,back6,back7:inner};rows6.push(six);
  for(let mask8=0;mask8<32;mask8++){
   const inner8=bits(mask8,5),low8=[],qq=[0];let yes=true;
   for(let r=0;r<5;r++){
    if(qq[r]<0||qq[r]>18||Math.floor((qq[r]+inner8[r])/10)!==inner[r]){yes=false;break;}
    low8[r]=Math.floor((qq[r]+low7[r])/10);
    if(r===4)break;
    qq[r+1]=r===0
     ?qq[r]+low7[r]+q[r]+inner[r]-10*(low8[r]+back6[r])
     :2*qq[r]+low7[r]+inner8[r]-10*(low8[r]+inner[r]);
   }
   if(!yes)continue;
   const seven={six_index:rows6.length-1,q:qq,low8,back8:inner8};rows7.push(seven);
   for(let m8=0;m8<=18;m8++)for(let mb9=0;mb9<=1;mb9++){
    if(Math.floor((m8+mb9)/10)!==inner8[0])continue;
    const ml9=Math.floor((m8+low8[0])/10);
    const k8=m8+low8[0]+qq[0]+inner8[0]-10*(ml9+inner[0]);
    for(let mask9=0;mask9<16;mask9++){
     const nextBits=[mb9,...bits(mask9,4)],low9=[ml9],qqq=[m8,k8];let good=true;
     for(let r=1;r<=4;r++){
      if(qqq[r]<0||qqq[r]>18||Math.floor((qqq[r]+nextBits[r])/10)!==inner8[r]){good=false;break;}
      low9[r]=Math.floor((qqq[r]+low8[r])/10);
      qqq[r+1]=2*qqq[r]+low8[r]+nextBits[r]-10*(low9[r]+inner8[r]);
     }
     if(!good)continue;
     const rec={seven_index:rows7.length-1,q:qqq,low9,back9:nextBits};
     const exact=q[1]===6&&q[2]===13&&q[3]===6&&q[4]===13&&q[5]===7&&
      JSON.stringify(qq)==="[0,0,1,4,9]"&&JSON.stringify(inner8.slice(1))==="[1,1,1,1]"&&
      [9,18].includes(m8)&&m8>=9&&JSON.stringify(qqq.slice(1))==="[9,9,9,9,0]"&&
      JSON.stringify(low8.slice(1))==="[0,0,0,1]"&&JSON.stringify(low9.slice(1))==="[0,0,0,1]"&&
      JSON.stringify(nextBits.slice(1))==="[1,1,1,1]";
     ck("complete generalized zero-zero forward block g="+g+" row="+rows8.length,exact,{six,seven,eight:rec});
     rows8.push(rec);
    }
   }
  }
 }
 const mSet=[...new Set(rows8.map(r=>r.q[0]))].sort((a,b)=>a-b);
 ck("nonvacuous and both M8 alternatives g="+g,rows8.length>0&&JSON.stringify(mSet)==="[9,18]",{six:rows6.length,seven:rows7.length,eight:rows8.length,m_set:mSet});
 reports.push({g,counts:{six:rows6.length,seven:rows7.length,eight:rows8.length},m8_set:mSet,rows6,rows7,rows8});
}
return {schema:"generalized-zero-zero-forward-block-data-v1",status:"NECESSARY_LOCAL_TRANSFER_ONLY",context_pins:input.context_pins,specification:input.specification,
 checks,check_count:checks.length,reports,limitations:[
  "Both g values use only the common forward domain; no upstream X/W/V/S equation is imposed.",
  "The column-six F/A growth equations and E reflected carry are explicit.",
  "Only the necessary local column-seven/eight equations used by the analytic proof are tested.",
  "Positive tuples are not actual196 occurrences or full global orbits; no native proof is claimed."
 ]};
