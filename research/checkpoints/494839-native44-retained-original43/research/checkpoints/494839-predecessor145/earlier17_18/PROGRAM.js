function earlier17And18TailInverse(inv,fixed19,leftRows,newBad){
 const expect=(x,m)=>{if(!x)throw Error(m);},key=r=>[r.V,r.K,r.x,r.y].join(","),bad=new Set(newBad),norm=(q,c)=>{const ds=[];for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);}return{ds,c};};
 const inlet=t=>{const r=leftRows[t%8],cut=Math.floor((t+3)/4),rev=r.slice().reverse();return{L:norm(r.slice(0,cut%20),norm(r.concat(r),0).c).c,H:norm(r.slice(cut%20).reverse(),norm(rev.concat(rev),0).c).c,D:(r[(cut+19)%20]+norm(r.slice((cut+20)%20).reverse(),norm(rev.concat(rev),0).c).c)%10};};
 const i17=inlet(17),i18=inlet(18),p18=[1,15,12,8,12,12,17,9,7],p19=[6,7,9,11,11,6,11,7,17],p17A=[10,7,6,4,6,6,8,9,13],p17B=[10,7,6,4,6,6,8,14,13];
 const graph18=[],graph17=[],parent19=new Map(),records=[];let checks18=0,checks17=0;
 function nextStationary(target,L,H,mode,D){let states=[{tail:[],L,H,D}];for(const r of target){const next=[];for(const s of states)for(let q=0;q<19;q++)for(let hn=0;hn<2;hn++){if(Math.floor((q+hn)/10)!==s.H)continue;const out=(q+s.L)%10+(mode===0?(q+hn)%10:s.D);if(out===r)next.push({tail:s.tail.concat([q]),L:Math.floor((q+s.L)/10),H:hn,D:(q+hn)%10});}states=next;}return states;}
 function fullCheck(t,Q,R,c){const I=t===17?i17:i18,lo=norm(Q,I.L),hi=norm(Q.slice().reverse(),c);expect(hi.c===I.H,"same original high exit "+t);for(let j=0;j<13;j++)expect(lo.ds[j]+(t===17?hi.ds[12-j]:j===0?I.D:hi.ds[13-j])===R[j],"same full edge "+t);return lo.c;}
 function expand(E,st){const k=[E,...st.slice(0,5)].join(",");if(parent19.has(k))return parent19.get(k);const ids=[],target=st.slice(0,3),c19=st[3],low19=st[4],t19=E===6?12:17;
  for(const T of E===6?[5,14]:[9])for(const h10 of E===6?[0,1]:[1]){
   const prefix18=p18.concat([T]),L10=norm(prefix18,i18.L).c,srcs=nextStationary(target,L10,h10,1,(T+h10)%10);
   for(const a of srcs){const Q18=prefix18.concat(a.tail),Q19=p19.concat([t19,...target]);expect(fullCheck(18,Q18,Q19,a.H)===a.L,"low18");checks18++;
    const rec18={id:graph18.length,E,T,h10,tail:a.tail,c18:a.H,low18:a.L,c19,low19,clock_one_ok:!(a.tail[2]===9&&a.L!==a.H&&c19===a.H),predecessors17:[]};graph18.push(rec18);ids.push(rec18.id);
    const opts=[{branch:"A",prefix:p17A,tenth:T===5?12:T===14?16:14,h10:T===14?1:0},...(T===14?[{branch:"B",prefix:p17B,tenth:6,h10:1}]:T===9?[{branch:"B4",prefix:p17B,tenth:4,h10:0},{branch:"B9",prefix:p17B,tenth:9,h10:0}]:[])];
    for(const op of opts){const prefix17=op.prefix.concat([op.tenth]),L17=norm(prefix17,i17.L).c,src17=nextStationary(a.tail,L17,op.h10,0,0);
     for(const b of src17){const Q17=prefix17.concat(b.tail);expect(fullCheck(17,Q17,Q18,b.H)===b.L,"low17");checks17++;const threeBad=a.tail[2]===9&&b.L!==b.H&&a.L===b.H&&a.H===b.H&&c19===b.H;
      const rec17={id:graph17.length,parent18:rec18.id,branch:op.branch,tenth:op.tenth,h10:op.h10,tail:b.tail,c17:b.H,low17:b.L,three17_ok:!threeBad};graph17.push(rec17);rec18.predecessors17.push(rec17.id);
     }
    }
   }
  }
  parent19.set(k,ids);return ids;
 }
 const modes={baseline:new Map(),earlier18:new Map(),earlier17:new Map(),three17:new Map(),four17:new Map()};let fourRejects=0;
 for(let fi=0;fi<fixed19.records.length;fi++){const fr=fixed19.records[fi],r=inv.preimages[fr.preimage],c=r.phase20_contexts[fr.context],tg=fixed19.targets[fr.target],groups=[];
  for(let si=0;si<tg.states.length;si++){const cs=fr.choices.filter(ch=>ch[0]===si&&ch[2]);if(!cs.length)continue;const ids=expand(c.E,tg.states[si]),valid18=ids.filter(i=>graph18[i].clock_one_ok),valid17=valid18.flatMap(i=>graph18[i].predecessors17),valid3=valid17.filter(i=>graph17[i].three17_ok),valid4=[];
   for(const pi of valid3){const p=graph17[pi],a=graph18[p.parent18],code=10*(128*p.low17+64*p.c17+32*a.low18+16*a.c18+8*a.low19+4*a.c19+2*c.l3+c.c20)+(a.tail[2]+a.c18)%10;if(bad.has(code))fourRejects++;else valid4.push(pi);}
   groups.push({state19:si,future_three:cs.map(x=>x[1]),future_four:cs.filter(x=>x[3]).map(x=>x[1]),predecessors18:valid18,predecessors17:valid17,predecessors17_three:valid3,predecessors17_four:valid4});
  }
  const rec={fixed19_record:fi,groups};records.push(rec);const k=key(r),put=(name,g)=>{if(g!==undefined&&!modes[name].has(k))modes[name].set(k,{record:records.length-1,group:g});};
  put("baseline",groups.length?0:undefined);put("earlier18",groups.findIndex(g=>g.predecessors18.length)>=0?groups.findIndex(g=>g.predecessors18.length):undefined);put("earlier17",groups.findIndex(g=>g.predecessors17.length)>=0?groups.findIndex(g=>g.predecessors17.length):undefined);put("three17",groups.findIndex(g=>g.predecessors17_three.length)>=0?groups.findIndex(g=>g.predecessors17_three.length):undefined);put("four17",groups.findIndex(g=>g.predecessors17_four.length&&g.future_four.length)>=0?groups.findIndex(g=>g.predecessors17_four.length&&g.future_four.length):undefined);
 }
 const original=inv.modes.three.surviving_parameters;expect(modes.baseline.size===156,"baseline156");const out={};for(const[n,m]of Object.entries(modes)){const live=original.filter(p=>m.has(key(p)));out[n]={roots:live.length,triples:new Set(live.map(p=>[p.V,p.K,p.x].join(","))).size,surviving_parameters:live,excluded_parameters:original.filter(p=>!m.has(key(p))),witnesses:[...m.entries()].map(([parameter,witness])=>({parameter,witness}))};}
 return{schema:"P196.fixed-earlier17-18-tail-inverse.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",known_prefixes:{p18,p19,p17A,p17B},inlets:{i17,i18},graph18,graph17,records,modes:out,counts:{distinct19_states:parent19.size,states18:graph18.length,states17:graph17.length,full_new_edge18_checks:checks18,full_new_edge17_checks:checks17,context_records:records.length,four_rejections:fourRejects},old_model_replays:0,Lean_invocations:0};
}