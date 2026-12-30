"use strict";
function check(source){
  const checks=[],need=(pass,id)=>checks.push({id,pass:!!pass});
  const compact=s=>s.replace(/\s+/g," ").trim();
  const has=t=>compact(source).includes(compact(t));
  for(const [id,text]of Object.entries({
    oldest_width:"private theorem oldest_width_corners",
    width_cases:"W=5 ∨ W=6 ∨ W=7 ∨ W=8 ∨ W=9",
    even_reflection:"change v 4=v 5 at mirror",
    width10_k:"have kZero : k=0 := atTen ten",
    same_widths:"have sameW : W+1=R",
    same_ng1:"have sameY : K=n",
    same_ng2:"have sameZ : R=K",
    grow_sixth:"nextColumns v W 5=(v 5+carry v 5)%10+(v 4+carry v (W-5))%10",
    nongrow_sixth_z:"q 5=(p 5+1)%10+(p 5+carry p (R-6))%10",
    nongrow_sixth_y:"columnSum d n 5=(q 5)%10+(q 5+carry q (K-6))%10",
    reverse_w:"SevenColumn.carry (v 5) (carry v (W-6))=k",
    reverse_z:"SevenColumn.carry (p 5) (carry p (R-6))=u",
    reverse_y:"SevenColumn.carry (q 5) (carry q (K-6))=1-u",
    low_w:"carry q 5=0 ∧ carry q (W-5)=k",
    low_z:"carry q 5=1 ∧ carry q (K-5)=u",
    low_y:"carry q 5=0 ∧ carry q (K-5)=1-u",
    far_p_at10:"simpa only [show R-5=6 by omega] using zf5",
    far_q_at10:"simpa only [show K-5=6 by omega] using yf5",
    coincident_inner:"simpa only [show R-6=5 by omega,zl5] using sixthZ",
    scalar_call:"coupled_width_ten_impossible q p v u ubit adTen w4 zl5 farP yl5 farQ mapP mapQ",
    final_lower:"u<2 ∧ 12≤n ∧ 6≤t",
    final_oldest:"11≤W ∧ 12≤K ∧ 12≤R",
    terminal_bundle:"sixthW,sixthZ,sixthY,reverseW6,reverseZ6,reverseY6",
    actual_clock:"actual_width_five_three (t-3) W w (by omega) canW"
  }))need(has(text),id);
  const short_rows=[],ten_rows=[];
  for(let a=0;a<2;a++)for(let u=0;u<2;u++){
    const h=[12,3+9*a,13,9,1+2*u];
    for(let W=5;W<=9;W++){
      let reason,consistent;
      if(W===5){reason="q0=q4";consistent=h[0]===h[4];}
      if(W===6){reason="q2=q3";consistent=h[2]===h[3];}
      if(W===7){reason="q2=q4";consistent=h[2]===h[4];}
      if(W===8){reason="q3=q4";consistent=h[3]===h[4];}
      if(W===9){reason="q4 even";consistent=h[4]%2===0;}
      short_rows.push({a,u,W,reason,consistent});
    }
    const W=10,R=11,K=11,n=11,k=0,v4=1+2*u,v5=v4;
    const p5=v5%10+v4+k,lowP=1,farP=u;
    const p6=Math.floor((p5+lowP)/10);
    const q5=(p5+1)%10+(p5+1)%10,lowQ=0,farQ=1-u;
    const q6=Math.floor((q5+lowQ)/10);
    ten_rows.push({a,u,W,R,K,n,k,v4,v5,p5,p6,required_p6:farP,q5,q6,required_q6:farQ,consistent:p6===farP&&q6===farQ});
  }
  need(short_rows.length===20&&short_rows.every(x=>!x.consistent),"all_short_width_corners");
  need(ten_rows.length===4&&ten_rows.every(x=>!x.consistent),"all_a_u_width10_cases");
  need(ten_rows.filter(x=>x.u===1).every(x=>x.p6===0&&x.required_p6===1),"u1_first_ng_carry_contradiction");
  need(ten_rows.filter(x=>x.u===0).every(x=>x.p5===2&&x.q5===6&&x.q6===0&&x.required_q6===1),"u0_second_ng_carry_contradiction");
  return {scope:"BOUND_ONLY_WIDTH_AND_SIXTH_EMISSIONS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,short_rows,ten_rows,native:0,whole_source_peer:false};
}
if(typeof module!=="undefined")module.exports={check};
