"use strict";
// One finite diagnostic; it is not a proof or cap solver.
// The original physical prefix predicate is transcribed from the pinned
// Spec/ExceptionalPrefix/OuterThird51Finite/HeadDomains definitions.
function inspectCoherentFourth(input) {
  const assert=(b,m)=>{if(!b)throw Error(m);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const at=(a,j)=>a[j]??0;
  const rev=a=>a.slice().reverse();
  const norm=(src,c)=>{const digits=[];for(const x of src){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return {digits,carry:c};};
  const row=t=>input.leftRows[t%8];
  const cut=t=>Math.floor((t+3)/4);
  const clock=t=>t%2===0?1:0;
  const advance=t=>t%4===0?1:0;
  const low=(t,j)=>{const r=row(t),c=norm(r.concat(r),0).carry;return norm(r.slice(0,j%20),c).carry;};
  const high=(t,j)=>{const r=row(t),rr=rev(r),c=norm(rr.concat(rr),0).carry;return norm(rev(r.slice(j%20)),c).carry;};
  const highDigit=(t,j)=>(at(row(t),j%20)+high(t,j+1))%10;
  const raw=(t,src,c)=>{
    const l=norm(src,low(t,cut(t))).digits;
    const h=rev(norm(rev(src),c).digits);
    return src.map((_,i)=>l[i]+(clock(t)===0?h[i]:i===0?highDigit(t,cut(t)+19):h[i-1]));
  };
  const next=(t,src,c)=>{const r=raw(t,src,c);return advance(t)===1?r.slice(1):r;};
  const edge=(t,src,dst,c)=>{
    if(!(t<240&&src.length>0&&c>=0&&c<=1&&src.every(x=>0<=x&&x<=18)&&dst.every(x=>0<=x&&x<=18)))return false;
    if(norm(rev(src),c).carry!==high(t,cut(t)))return false;
    const r=raw(t,src,c);
    return advance(t)===1?at(r,0)===at(row((t+1)%240),cut(t)%20)&&eq(r.slice(1),dst):eq(r,dst);
  };
  const heads=t=>t%80===25?[6,8]:t%80===26?[12,17]:t%80===27?[9,14]:t%80===45?[4,9]:[at(row(t),cut(t)%20)];
  const carryHistory=(z,u,v,w)=>{
    const r=z%10;
    return r===0&&v===0 || r===1&&u===0&&v===1&&w===0 || r===2&&v===1 ||
      r===4&&u===1&&v===0 || r===5&&v===u&&(u!==1||w===0) ||
      r===6&&u===1&&v===1 || r===7&&u===0&&v===1;
  };
  const results=[];
  for(const start of input.starts){
    let attempted=0,accepted=0,edgeCalls=0;
    const failures={},pairs=[],witnesses=[];
    for(const [y,z] of input.jointPairs){
      const xs=[],portStates=[],pairWitnesses=[];
      for(let x=0;x<=18;x++){
        let okX=false;
        for(let mask=0;mask<16;mask++){
          attempted++;
          const carries=Array.from({length:4},(_,j)=>(mask>>j)&1);
          const prefixes=[[12,y,z,x]],high3=[];
          let valid=true;
          for(let j=0;j<4;j++){
            const src=prefixes[j],t=start+j,c=carries[j],dst=next(t,src,c);
            high3.push(Math.floor((src[3]+c)/10));
            edgeCalls++;
            if(!edge(t,src,dst,c)){failures["edge"+j]=(failures["edge"+j]??0)+1;valid=false;break;}
            if(!heads(t+1).includes(at(dst,0))){failures["head"+j]=(failures["head"+j]??0)+1;valid=false;break;}
            prefixes.push(dst);
            const m=input.middle_take2[j+1];
            if(m&&!eq(dst.slice(0,2),m)){failures["middle"+(j+1)]=(failures["middle"+(j+1)]??0)+1;valid=false;break;}
          }
          if(valid&&!input.final_second.includes(at(prefixes[4],1))){failures.final_second=(failures.final_second??0)+1;valid=false;}
          if(!valid)continue;
          assert(carryHistory(z,high3[0],high3[2],high3[3]),"Accepted coherent extension violates the pending depth3 history");
          accepted++;okX=true;
          const record={y,z,x,inward:carries,high3,prefixes};
          witnesses.push(record);pairWitnesses.push(record);
          const ps=x*2+carries[0];if(!portStates.includes(ps))portStates.push(ps);
        }
        if(okX)xs.push(x);
      }
      const r=z%10;
      const old=Array.from({length:19},(_,i)=>i).filter(x=>r===4||r===6?x>=9:r===1||r===7?x<=9:true);
      pairs.push({y,z,allowed_fourth:xs,allowed_x_inward0_codes:portStates.sort((a,b)=>a-b),prior_threshold_allowed:old,new_fourth_exclusions:old.filter(x=>!xs.includes(x)),accepted_carry_histories:pairWitnesses.length});
    }
    results.push({start,attempted,accepted,edgeCalls,failures,pairs,witnesses});
  }
  assert(results.every(r=>r.attempted===14*19*16),"complete finite input count");
  const stripped=r=>({pairs:r.pairs,witnesses:r.witnesses});
  assert(results.every(r=>eq(stripped(r),stripped(results[0]))),"independent phase results differ");
  return {schema:"p196-fourth53-coherent-result-v1",classification:"UNVERIFIED_FINITE_ARITHMETIC_DIAGNOSTIC",input_scope:"actual independent starts; local suffix carries not a full cap witness",all_offsets_compared:true,results};
}
