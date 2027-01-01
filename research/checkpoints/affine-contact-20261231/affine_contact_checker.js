// Exact piecewise one-parameter folded-contact checker (paper-backed, not Lean-certified).
function contactEngine(){
  const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],sub=(a,b)=>plus(a,neg(b)),val=(a,x)=>a[0]+a[1]*x,one=[1n,0n],zero=[0n,0n];
  const req=(p,s)=>{if(!p)throw Error(s)};
  const equal=(a,b)=>a[0]===b[0]&&a[1]===b[1];
  // Integer interval [lo,hi]; null denotes infinity. Choose execution at lo.
  function advance(row,lo,hi=null){
    const start=lo;let upper=hi;
    req(lo>=0n&&(hi===null||hi>=lo),"bad interval");
    const ge=a=>{
      req(val(a,start)>=0n,"guard false at representative");
      if(a[1]<0n){const h=a[0]/(-a[1]);req(h>=start,"invalid guard bound");if(upper===null||h<upper)upper=h;}
    };
    const nonzero=a=>{
      req(val(a,start)>=0n,"negative run");
      if(val(a,start)===0n){ge(a);ge(neg(a));return false;}
      ge(sub(a,one));return true;
    };
    const min=(a,b)=>{if(val(a,start)<=val(b,start)){ge(sub(b,a));return a;}ge(sub(sub(a,b),one));return b;};
    const append=(r,q,l)=>{if(!nonzero(l))return;if(r.length&&r.at(-1)[0]===q)r.at(-1)[1]=plus(r.at(-1)[1],l);else r.push([q,l]);};
    const {runs,center}=row;
    req(center===null||(Number.isInteger(center)&&center>=0&&center<=9),"invalid center");
    const norm=[];for(const [q,l] of runs){req(Number.isInteger(q)&&q>=0&&q<=18,"invalid coefficient");append(norm,q,l);}
    req(norm.length&&norm[0][0]>0,"nonpositive outer coefficient");
    const cols=[];let half=zero;
    for(const [q,l] of norm){append(cols,q,l);half=plus(half,l);}
    if(center!==null)append(cols,2*center,one);
    for(const [q,l] of [...norm].reverse())append(cols,q,l);
    const digits=[];let carry=0;
    for(const [q,l] of cols){append(digits,(q+carry)%10,one);carry=Math.floor((q+carry)/10);append(digits,(q+carry)%10,sub(l,one));}
    const grow=carry===1;
    if(grow)append(digits,1,one);
    req(digits.at(-1)[0]>0,"noncanonical output");
    const odd=(center!==null)!==grow;if(grow&&center!==null)half=plus(half,one);
    let i=digits.length-1,j=0,il=digits[i][1],jl=digits[j][1],h=half,safe=false;
    const out=[];
    while(nonzero(h)){
      const n=min(h,min(il,jl));req(nonzero(n),"empty overlap");
      append(out,digits[i][0]+digits[j][0],n);safe ||= digits[i][0]!==digits[j][0];
      h=sub(h,n);il=sub(il,n);jl=sub(jl,n);
      if(nonzero(h)){
        if(!nonzero(il)){i--;il=digits[i][1];}
        if(!nonzero(jl)){j++;jl=digits[j][1];}
      }
    }
    let nextCenter=null;
    if(odd){if(!nonzero(il)){i--;req(i>=0,"missing center");il=digits[i][1];}req(nonzero(il),"missing center run");nextCenter=digits[i][0];}
    return {lo,hi:upper,row:{runs:out,center:nextCenter},safe,grow};
  }
  function partition(row,lo=0n,hi=null){
    const edges=[];let x=lo;
    while(hi===null||x<=hi){
      const e=advance(row,x,hi);edges.push(e);
      if(e.hi===null||e.hi===hi)break;x=e.hi+1n;
    }
    return edges;
  }
  function materialize(row,x){
    const q=[];for(const [v,l] of row.runs){const len=val(l,x);req(len>=0n&&len<1000000n,"materialization bound");for(let k=0n;k<len;k++)q.push(v);}
    return {q,center:row.center};
  }
  function makeNumber(row,x){
    const {q,center}=materialize(row,x),a=q.map(v=>Math.min(9,v)),b=q.map(v=>v-Math.min(9,v)).reverse();
    req(a[0]>0,"invalid first digit");return BigInt(a.join("")+(center===null?"":String(center))+b.join(""));
  }
  function fold(n){const s=String(n),q=[];let safe=false;for(let i=0;i<Math.floor(s.length/2);i++){q.push(+s[i]+ +s[s.length-1-i]);safe ||= s[i]!==s[s.length-1-i];}return {q,center:s.length%2?+s[Math.floor(s.length/2)]:null,safe};}
  function domainGe(a,lo,hi){return val(a,lo)>=0n&&(a[1]>=0n||(hi!==null&&val(a,hi)>=0n));}
  // A covering edge from one exact output cell to another family. No sampled matching.
  // Source and target runs must already be normalized with positive lengths on their cells.
  function match(source,target){
    const S=source.row,T=target.row;
    if(S.center!==T.center||S.runs.length!==T.runs.length)return null;
    let a=null,b=null;
    const singleton=source.hi===source.lo;
    for(let i=0;i<S.runs.length;i++){
      const [q,l]=S.runs[i],[p,k]=T.runs[i];if(q!==p)return null;
      const v=singleton?[val(l,source.lo),0n]:l;
      if(k[1]===0n){if(!equal(v,k))return null;continue;}
      if(v[1]%k[1]!==0n||(v[0]-k[0])%k[1]!==0n)return null;
      const aa=v[1]/k[1],bb=(v[0]-k[0])/k[1];
      if(a!==null&&(a!==aa||b!==bb))return null;a=aa;b=bb;
    }
    if(a===null){a=0n;b=target.lo;}
    if(!domainGe([b-target.lo,a],source.lo,source.hi))return null;
    if(target.hi!==null&&!domainGe([target.hi-b,-a],source.lo,source.hi))return null;
    return {a,b};
  }
  function verifyGraph(nodes,root=0){
    req(Number.isInteger(root)&&root>=0&&root<nodes.length,"bad root");
    const seen=new Set(),queue=[root];
    while(queue.length){
      const i=queue.pop();if(seen.has(i))continue;seen.add(i);
      const node=nodes[i];req(node.lo>=0n&&(node.hi===null||node.hi>=node.lo),"bad node interval");
      // Positive run and canonical shape on the whole cell.
      let prev=-1;for(const [q,l] of node.row.runs){req(q!==prev&&domainGe(sub(l,one),node.lo,node.hi),"noncanonical node");prev=q;}
      const edges=partition(node.row,node.lo,node.hi);
      req(edges.length===node.targets.length,"edge count");
      for(let j=0;j<edges.length;j++){
        const e=edges[j],k=node.targets[j];req(e.safe,"unsafe edge");req(Number.isInteger(k)&&k>=0&&k<nodes.length,"bad target");
        req(match(e,nodes[k])!==null,"noncovering edge");queue.push(k);
      }
    }
    return seen.size;
  }
  return {advance,partition,materialize,makeNumber,fold,match,verifyGraph,val};
}
function tests(E){
  let comparisons=0,cells=0,splits=0;
  const check=(row,lo,hi)=>{
    const es=E.partition(row,lo,hi);cells+=es.length;splits+=Number(es.length>1);
    for(let x=lo;x<= (hi===null?lo+12n:hi);x++){
      const e=es.find(e=>x>=e.lo&&(e.hi===null||x<=e.hi));if(!e)throw Error("coverage gap");
      const n=E.makeNumber(row,x),m=n+BigInt(String(n).split("").reverse().join(""));
      const f=E.fold(m),r=E.materialize(e.row,x);
      if(f.center!==r.center||String(f.q)!==String(r.q)||f.safe!==e.safe)throw Error("direct decimal mismatch");
      comparisons++;
    }
  };
  for(let a=1;a<=18;a++)for(let b=0;b<=18;b++)for(let c=0;c<=18;c++){
    // vanishing middle run, crossing-length comparator and variable terminal run
    check({runs:[[a,[1n,0n]],[b,[0n,1n]],[c,[5n,-1n]]],center:(a+b+c)%11===10?null:(a+b+c)%10},0n,5n);
    check({runs:[[a,[1n,1n]],[b,[2n,0n]],[c,[0n,2n]]],center:null},0n,null);
  }
  // explicit negative control: a safe edge alone is not a closed graph.
  let rejected=false;try{E.verifyGraph([{row:{runs:[[9,[3n,1n]]],center:null},lo:0n,hi:null,targets:[0]}]);}catch(e){rejected=true;}
  if(!rejected)throw Error("unsafe graph accepted");
  return {comparisons,cells,splits,negativeControlRejected:rejected};
}
if(typeof require!=="undefined"&&require.main===module)console.log(tests(contactEngine()));
if(typeof module!=="undefined")module.exports={contactEngine,tests};
