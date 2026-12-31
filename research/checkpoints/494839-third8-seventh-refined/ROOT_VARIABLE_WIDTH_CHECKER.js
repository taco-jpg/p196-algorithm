function variableWidthSearch(leftRows, branch, sixth, options={}) {
  function norm(q,c){const ds=[];for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);}return{ds,c};}
  const C={};for(let t=5;t<=37;t++){const r=leftRows[t%8],cut=Math.floor((t+3)/4),rv=r.slice().reverse();const hi=j=>norm(r.slice(j%20).reverse(),norm(rv.concat(rv),0).c).c;C[t]={lo:norm(r.slice(0,cut%20),norm(r.concat(r),0).c).c,border:(r[(cut+19)%20]+hi(cut+20))%10};}
  function step(t,q,c){const low=norm(q,C[t].lo).ds,high=norm(q.slice().reverse(),c).ds.reverse();const v=low.map((x,i)=>x+(t%2?high[i]:i?high[i-1]:C[t].border));return t%4===0?v.slice(1):v;}
  const P={6:[[7,10,8,6],[15,0,17,12],[10,6,8,11],[1,13,17,2],[5,12,10],[11,5,1],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]],7:[[7,10,8,7],[15,0,17,14],[10,6,8,13],[1,13,17,6],[5,12,14],[11,5,10],[1,7,6],[3,14,12],[8,8],[17,16],[8,15],[17,11],[10]]};
  const R={18:[1],19:[6],20:[12],21:[9,5],22:[18,11],23:[16,11],24:[14,3],25:[8,12],26:[17,5],27:[14,13],28:[9,7],29:[17,11],30:[15,4],31:[8,10],32:[18,1],33:[10],34:[1],35:[6],36:[13],37:[12]};
  const tails=[
    {v:0,c:0,h:0,q35:[6,4,6],q36:[13,8,12],q37:[12,11],h36:1},
    {v:0,c:0,h:1,q35:[6,4,8],q36:[13,8,16],q37:[12,15],h36:1},
    {v:1,c:1,h:0,q35:[6,8,11],q36:[13,17,3],q37:[12,11],h36:0},
    {v:1,c:1,h:1,q35:[6,8,13],q36:[13,17,7],q37:[12,15],h36:0},
    {v:1,c:0,h:0,q35:[6,8,16],q36:[13,17,12],q37:[12,11],h36:1}
  ];
  const eq=(a,b)=>a.length>=b.length&&b.every((v,i)=>a[i]===v);
  function pack(q){let n=0;for(let i=q.length-1;i>=0;i--)n=n*19+q[i];return n;}
  function unpack(n,len){const q=[];for(let i=0;i<len;i++){q.push(n%19);n=Math.floor(n/19);}if(n!==0)throw Error("Packing overflow");return q;}
  function tailArm(u,v,x,a){if(v===0){if((x===10*u+1&&a===1)||(x===10*u+6&&a===0))return 0;if((x===10*u+2&&a===1)||(x===10*u+7&&a===0))return 1;}
    if(v===1){if((x===10*u+2&&a===0)||(x===10*u+6&&a===1))return 2;if((x===10*u+3&&a===0)||(x===10*u+7&&a===1))return 3;if(u===0&&((x===4&&a===1)||(x===9&&a===0)))return 4;}return -1;}
  const [w,x]=branch,width=options.width||10,stop=options.stop||37; if(width<6||width>10||stop<6||stop>37)throw Error('Unsupported finite diagnostic');let states=new Set();const seed=[7,10,8,w,x,sixth];function initial(q){if(q.length===width){states.add(pack(q)*8);return;}for(let v=0;v<19;v++)initial(q.concat([v]));}initial(seed);
  const levels=[];let len=width;
  for(let t=5;t<stop;t++){const next=new Set();let visited=0,passing=0,correlation_rejections=0;
    for(const key of states){const oldTag=key%8,q=unpack(Math.floor(key/8),len);for(const inlet of[0,1]){visited++;let tag=oldTag;const out=step(t,q,inlet),phase=t+1,pre=P[w][phase-5]||R[phase];if(!eq(out,pre))continue;
      if((phase===11&&out[3]>7)||(phase===19&&!(out[1]===7&&[9,14].includes(out[2])))||(phase===20&&!(out[1]===15&&out[2]===9))||(phase===25&&![10,14].includes(out[2]))||(phase===29&&![12,13].includes(out[2]))||(phase===33&&![1,3,5,7].includes(out[1])))continue;
      if(phase===29)tag=out[2]-11;
      if(t===29)tag=1+2*(oldTag-1)+Math.floor((q[3]+inlet)/10);
      if(t===31&&Math.floor((q[3]+inlet)/10)!==1){correlation_rejections++;continue;}
      if(t===33){const u=Math.floor((q[1]-1)/4),v=((q[1]-1)%4)/2,arm=tailArm(u,v,q[2],inlet);
        if(oldTag!==1+2*u+v||(u===1&&v===1&&q[2]===16)||norm(q.slice(2).reverse(),inlet).c!==u||!eq(out,[1,3+9*u+4*v,q[2]%10+(q[2]+inlet)%10])||arm<0){correlation_rejections++;continue;}tag=arm+3;}
      if(t>=34){const arm=oldTag-3,s=tails[arm];if(!s)throw Error("Missing tail state");
        if((t===34&&!eq(out,s.q35))||(t===35&&(!eq(out,s.q36)||norm(q.slice(2).reverse(),inlet).c!==s.v||inlet!==s.c))||(t===36&&(!eq(out,s.q37)||norm(q.slice(2).reverse(),inlet).c!==s.h36))){correlation_rejections++;continue;}}
      passing++;next.add(pack(out)*8+tag);
    }}
    states=next;if(t%4===0)len--;levels.push({phase:t+1,inputs:visited,passing,distinct:states.size,correlation_rejections});if(states.size===0)break;
  }
  return{schema:"P196_THIRD8_VARIABLE_WIDTH_CORRELATED_DIAGNOSTIC_V1",status:"COMPUTATIONAL_ONLY",branch,sixth,width,stop,starting_rows:Math.pow(19,width-6),boundary_inlets:stop-5,levels,terminal:[...states].map(k=>({row:unpack(Math.floor(k/8),len),tag:k%8,tail:(k%8)>=3?tails[(k%8)-3]:null})),qualification:"All initial free coefficients and every independent binary inlet are retained. Current rows merge only with identical future-relevant tags. Phase29 third and its SAME fourth-column carry determine both phase33 tags; the accepted phase31 cut3 and bad33 exclusions are imposed, then the accepted five-arm phase33/35/36/37 correlation is retained. No actual trajectory or Lean verification is claimed."};
}
