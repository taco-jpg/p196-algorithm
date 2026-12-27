(function audit(layers,bindings){
 const checks=[]; const check=(name,ok,detail)=>{checks.push({check:name,result:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name+" "+JSON.stringify(detail));};
 const decode=k=>({a2:Math.floor(k/4864),l2:Math.floor(k/2432)%2,h2:Math.floor(k/1216)%2,a3:Math.floor((k%1216)/64),l3:Math.floor(k/32)%2,h3next:Math.floor(k/16)%2,l4:Math.floor(k/8)%2,h4:Math.floor(k/4)%2,l5:Math.floor(k/2)%2,h5:k%2});
 const encode=s=>4864*s.a2+2432*s.l2+1216*s.h2+64*s.a3+32*s.l3+16*s.h3next+8*s.l4+4*s.h4+2*s.l5+s.h5;
 const bounded=s=>s.a2>=0&&s.a2<=18&&s.a3>=0&&s.a3<=18&&["l2","h2","l3","h3next","l4","h4","l5","h5"].every(k=>s[k]===0||s[k]===1);
 const p4=s=>(s.a3+s.l3)%10+(s.a3+s.h3next)%10;
 const p5=(s,t)=>(p4(t)+t.l4)%10+(p4(s)+t.h4)%10;
 const step=(s,t,d)=>t.l2===Math.floor((s.a2+s.l2)/10)&&s.h2===Math.floor((s.a2+t.h2)/10)&&s.a3===(t.a2+t.l2)%10+(s.a2+t.h2)%10&&t.l3===Math.floor((s.a3+s.l3)/10)&&s.h3next===Math.floor((t.a3+t.h3next)/10)&&t.l4===Math.floor((p4(s)+s.l4)/10)&&s.h4===Math.floor((p4(s)+t.h4)/10)&&t.l5===Math.floor((p5(s,t)+s.l5)/10)&&s.h5===Math.floor((p5(s,t)+t.h5)/10)&&((p5(s,t)+s.l5)%10+(p5(s,t)+t.h5)%10)%9===d;
 const terminal=s=>s.h3next===0&&s.l5===0&&s.h5===0&&((s.a2===4&&s.h2===0&&s.a3===5&&s.l3===0&&s.h4===1)||(s.a2===9&&s.l2===0&&s.h2===1&&s.a3===0&&s.l3===1&&s.h4===0)||(s.a2===13&&s.h2===1&&s.a3===5&&s.l3===0&&s.h4===1));
 function successors(s,d){
  const out=[],l2=Math.floor((s.a2+s.l2)/10),l3=Math.floor((s.a3+s.l3)/10),l4=Math.floor((p4(s)+s.l4)/10);
  for(let h2=0;h2<=1;h2++){if(s.h2!==Math.floor((s.a2+h2)/10))continue;
   for(let a2=0;a2<=18;a2++){if(s.a3!==(a2+l2)%10+(s.a2+h2)%10)continue;
    for(let a3=0;a3<=18;a3++)for(let h3next=0;h3next<=1;h3next++){if(s.h3next!==Math.floor((a3+h3next)/10))continue;
     const q4=(a3+l3)%10+(a3+h3next)%10;
     for(let h4=0;h4<=1;h4++){if(s.h4!==Math.floor((p4(s)+h4)/10))continue;
      const q5=(q4+l4)%10+(p4(s)+h4)%10,l5=Math.floor((q5+s.l5)/10);
      for(let h5=0;h5<=1;h5++){if(s.h5!==Math.floor((q5+h5)/10))continue;if(((q5+s.l5)%10+(q5+h5)%10)%9!==d)continue;
       const t={a2,l2,h2,a3,l3,h3next,l4,h4,l5,h5};if(!step(s,t,d)||!bounded(t))throw Error("Emission mismatch");out.push(t);
      }
     }
    }
   }
  }return out;
 }
 const seed={a2:1,l2:1,h2:0,a3:1,l3:1,h3next:0,l4:0,h4:0,l5:0,h5:1};
 check("exact_seed_code",encode(seed)===7393&&JSON.stringify(decode(7393))===JSON.stringify(seed),{seed,code:encode(seed)});
 check("literal_layer_counts",JSON.stringify(layers.map(x=>x.length))===JSON.stringify([1,6,40,17,32,32,116,133,144,128,9,0]),layers.map(x=>x.length));
 layers.forEach((xs,i)=>check("literal_layer_"+i+"_unique_bounded_inverse",new Set(xs).size===xs.length&&xs.every(u=>u>=0&&u<92416&&bounded(decode(u))&&encode(decode(u))===u),{count:xs.length}));
 const layer_certificates=[];
 for(let i=0;i<11;i++){const d=i%2===0?5:4; const rows=layers[i].map(u=>({from:u,label:d,to:successors(decode(u),d).map(encode)}));const union=[...new Set(rows.flatMap(x=>x.to))].sort((a,b)=>a-b); const expected=layers[i+1];check("layer_"+i+"_complete_step_certificate",JSON.stringify(union)===JSON.stringify(expected),{edge_count:rows.reduce((a,x)=>a+x.to.length,0),next_size:union.length});layer_certificates.push({layer:i,label:d,rows,union,edge_count:rows.reduce((a,x)=>a+x.to.length,0)});}
 const suffix_certificates=[];
 for(const i of [0,2,4,6,8,10]){const rows=layers[i].map(u=>({from:u,first_label:3,middle:successors(decode(u),3).map(v=>({code:encode(v),last_label:4,last:successors(v,4).map(w=>({code:encode(w),terminal:terminal(w)}))}))}));const bad=rows.flatMap(x=>x.middle.flatMap(v=>v.last)).filter(x=>x.terminal);const paths=rows.reduce((a,x)=>a+x.middle.reduce((b,v)=>b+v.last.length,0),0);check("layer_"+i+"_suffix_certificate",bad.length===0,{source_count:rows.length,middle_count:rows.reduce((a,x)=>a+x.middle.length,0),two_edge_paths:paths});suffix_certificates.push({layer:i,rows,two_edge_paths:paths});}
 return {schema:"e8-margin-two-residual-independent-fixed-certificate-checks-v1",status:"PASS_BOUNDED_CHECK_OF_GIVEN_CERTIFICATES_NOT_LEAN_EXECUTION",bindings,seed,seed_code:7393,layers,layer_counts:layers.map(x=>x.length),layer_certificates,suffix_certificates,check_count:checks.length,checks,ordinary_decide_claims_checked:17,coverage_proof_reproved:false,search_scope:"Only supplied literal layers and specified one-edge or 3,4 suffix obligations; no new word census or actual-history realization search.",native_execution:false,actual_return_claim:false};
})
