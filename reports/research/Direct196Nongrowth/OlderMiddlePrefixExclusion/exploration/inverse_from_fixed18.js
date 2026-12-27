(function analyzeFixedBackward18(input) {
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function carries(q){const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;}
  function next(q){const c=carries(q),d=q.map((x,i)=>(x+c[i])%10);if(c[q.length]!==0)d.push(c[q.length]);return d.map((x,i)=>x+d[d.length-1-i]);}
  function admissible(q){return q.length>0&&q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));}
  function inverse(target,growth,prefixes,label){
    if(!admissible(target))throw Error("inadmissible target "+label);
    const N=target.length-growth;if(N<=0)throw Error("bad width");
    const all=[],runs=[];let total=0;
    for(const prefix of (prefixes.length?prefixes:[[]])){
      const m=Math.floor(N/2),initial={a:0,b:growth,prev:-1,count:1,parents:[]};
      const levels=[new Map([["0,"+growth+",-1",initial]])],trace=[];
      for(let k=0;k<m;k++){
        const out=new Map(),edges=[];
        for(const [from,node]of levels[k]){
          for(let q=(k===0?1:0);q<=18;q++){
            if(k<prefix.length&&q!==prefix[k])continue;
            for(let inner=0;inner<=1;inner++){
              if(Math.floor((q+inner)/10)!==node.b)continue;
              const lowNext=Math.floor((q+node.a)/10);
              const output=growth?(q+node.a)%10+(k===0?1:(node.prev+node.b)%10):(q+node.a)%10+(q+inner)%10;
              if(output!==target[k])continue;
              const prev=growth?q:-1,key=lowNext+","+inner+","+prev;
              if(!out.has(key))out.set(key,{a:lowNext,b:inner,prev,count:0,parents:[]});
              const dst=out.get(key);dst.count+=node.count;dst.parents.push({from,q});
              edges.push({from,q,inner,to:key,output});
            }
          }
        }
        trace.push({index:k,required:target[k],start_states:[...levels[k].keys()],edges,end_states:[...out.keys()],partial_word_count:[...out.values()].reduce((s,n)=>s+n.count,0)});
        levels.push(out);
      }
      const finals=[];
      for(const [key,node]of levels[m]){
        if(N%2===0){
          const centerOK=!growth||target[m]===2*((node.prev+node.a)%10);
          if(node.a===node.b&&centerOK)finals.push({key,center:null,count:node.count});
        }else{
          for(let q=0;q<=18;q+=2){
            if(m<prefix.length&&q!==prefix[m])continue;
            if(Math.floor((q+node.a)/10)!==node.b)continue;
            const out=growth?(q+node.a)%10+(m===0?1:(node.prev+node.b)%10):2*((q+node.a)%10);
            if(out===target[m])finals.push({key,center:q,count:node.count});
          }
        }
      }
      const count=finals.reduce((s,n)=>s+n.count,0);total+=count;
      const words=[];
      function recover(level,key,suffix){
        if(level===0){const left=suffix.slice().reverse();words.push(left);return;}
        for(const e of levels[level].get(key).parents)recover(level-1,e.from,[...suffix,e.q]);
      }
      if(count>100000)throw Error("Explicit word output bound exceeded: "+label);
      for(const f of finals){
        words.length=0;recover(m,f.key,[]);
        for(const left of words){
          const q=f.center===null?[...left,...left.slice().reverse()]:[...left,f.center,...left.slice().reverse()];
          if(q.length!==N||!admissible(q)||carries(q)[N]!==growth||!eq(next(q),target)||!eq(q.slice(0,prefix.length),prefix))throw Error("inverse reconstruction failed "+label);
          all.push(q);
        }
      }
      runs.push({prefix,predecessor_width:N,target_width:target.length,growth,trace,final_states:finals,preimage_count:count});
    }
    if(new Set(all.map(q=>q.join(","))).size!==all.length)throw Error("duplicate inverse word");
    if(total!==all.length)throw Error("count/reconstruction disagreement");
    return {label,target,growth,predecessor_width:N,count:total,words:all,runs};
  }
  const results=[];
  for(let pi=0;pi<input.histories.results.length;pi++){
    const group=input.histories.results[pi];
    for(let ti=0;ti<group.targets.length;ti++){
      const t=group.targets[ti],w=t.witness,id="p"+(pi+1)+"-t"+(ti+1);
      if(w.A[w.v]!==11||!t.validity.conditional_A_v_eleven)throw Error("not conditional11 "+id);
      for(const name of ["H","G","F","A","E","D"])if(!admissible(w[name]))throw Error("bad fixed word "+id+name);
      const names=["H","G","F","A","E","D"];
      for(let k=0;k<5;k++)if(!eq(next(w[names[k]]),w[names[k+1]]))throw Error("bad fixed step "+id);
      const record={id,G_columns:t.G_columns,fixed_witness:w,branch:pi===0?"DIRECT_GROWTH":"TWO_NONGROWTH_THEN_GROWTH",extensions:[],stages:[]};
      if(pi===0){
        const a=inverse(w.H,1,input.growthSources,id+":J->H");record.stages.push(a);
        for(const J of a.words)record.extensions.push({J});
      }else{
        const pref=pi===1?[2,7,1,8,3]:[2,7,1,8,4];
        const a=inverse(w.H,0,[pref],id+":J->H");record.stages.push(a);
        for(let ji=0;ji<a.words.length;ji++){
          const J=a.words[ji],b=inverse(J,0,[[1,3,10,13,11]],id+":K->J:"+ji);record.stages.push(b);
          for(let ki=0;ki<b.words.length;ki++){
            const K=b.words[ki],c=inverse(K,1,input.forkSources,id+":M->K:"+ji+":"+ki);record.stages.push(c);
            for(const M of c.words)record.extensions.push({J,K,M});
          }
        }
      }
      record.full_extension_count=record.extensions.length;
      record.first_stage_count=record.stages[0].count;
      results.push(record);
    }
  }
  return {schema:"p196-fixed-conditional18-older-forks-backward-analysis-v1",status:"EXACT_FINITE_DATA_LEAN_UNEXECUTED",results,
    qualifications:["Only the supplied18 complete H/G/F/A/E/D words are held fixed.","Branch1 tests growing J->H; branches2/3 test nongrowing J->H, nongrowing K->J, growing M->K, as the complete accepted API requires.","Every emitted predecessor is checked by the full forward nextColumns calculation.","Counts use a finite state DAG with exhaustive coefficient0..18 and actual carry0..1 choices; no unexamined paths are discarded.","No orbit196 occurrence, canonical actual ancestry, or global recurrence claim follows."],native:0,host:0,provider_original:0,refs:0};
})