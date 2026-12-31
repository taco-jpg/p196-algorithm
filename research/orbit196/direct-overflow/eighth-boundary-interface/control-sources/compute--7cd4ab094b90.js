
// Bounded boundary-state contraction over literal saved seven-prefix rows.
// rows = [cacheCode19(word), filtered_predecessor_codes, original_blob_index].
// cacheCode19 is a local seven-digit encoding, NOT Agent124.wordCode.
// Missing rows stay OPEN with all19 states. No inverse or orbit calculation.
// Scalar equations are exactly EighthBoundaryLift24c2, projecting high carry.
const ALL=(1<<19)-1,POW5=19**5,POW6=19**6;
function encode(w){return w.reduce((a,x,i)=>a+x*19**i,0);}
function decode(c){const w=[];for(let i=0;i<7;i++){w.push(c%19);c=Math.floor(c/19);}return w;}
function pop(x){let n=0;for(;x;x&=x-1)n++;return n;}
function outputMask(q,v0,v6,available){
  const q0=q%19,q5=Math.floor(q/POW5)%19,q6=Math.floor(q/POW6)%19;
  let tmp=q,c=0;for(let j=0;j<6;j++){c=Math.floor((tmp%19+c)/10);tmp=Math.floor(tmp/19);}
  const c6=c,c7=Math.floor((q6+c6)/10);
  const growth=q0===9?(v0===10?1:0):(q0>=10?1:0);
  let out=0;
  for(let x=0;x<19;x++)if(available&(1<<x)){
    for(let k=0;k<2;k++){
      const h=Math.floor((x+k)/10);
      const seventh=(q6+c6)%10+(growth?(q5+Math.floor((q6+h)/10))%10:(q6+h)%10);
      if(seventh!==v6)continue;
      const y=(x+c7)%10+(growth?(q6+h)%10:(x+k)%10);
      out|=1<<y;
    }
  }
  return out;
}
function start(rows){
  return{round:0,masks:rows.map(()=>ALL),old_word_live:rows.map(()=>1),converged:false};
}
function advance(rows,state,budget){
  const id=Object.create(null);rows.forEach((r,i)=>id[r[0]]=i);
  const layers=[];let converged=false;
  for(let step=0;step<budget;step++){
    const masks=[],wordLive=[],changes=[];let removed=0,wordRemoved=0;
    for(let i=0;i<rows.length;i++){
      const [code,preds]=rows[i],before=state.masks[i];let out=0;
      if(before){const v0=code%19,v6=Math.floor(code/POW6)%19;
        for(const q of preds){const j=id[q],a=j===undefined?ALL:state.masks[j];
          if(a)out|=outputMask(q,v0,v6,a);
          if((out&before)===before)break;
        }
      }
      masks[i]=before&out;
      const gone=before&~masks[i];if(gone){changes.push([i,gone]);removed+=pop(gone);}
      let live=0;if(state.old_word_live[i])for(const q of preds){const j=id[q];if(j===undefined||state.old_word_live[j]){live=1;break;}}
      wordLive[i]=live;if(state.old_word_live[i]&&!live)wordRemoved++;
    }
    state={round:state.round+1,masks,old_word_live:wordLive,converged:removed===0&&wordRemoved===0};
    layers.push({round:state.round,removed_states:removed,removed_plain_heads:wordRemoved,changes});
    if(state.converged){converged=true;break;}
  }
  const newWhole=rows.flatMap((r,i)=>state.masks[i]===0&&state.old_word_live[i]?[{word:decode(r[0]),index:i}]:[]);
  const roots=[[1,7,7,8,14,14,9],[18,7,5,8,13,9,16],[4,14,3,4,8,9,8]];
  const summary={round:state.round,converged:state.converged,known_heads:rows.length,
    live_states:state.masks.reduce((n,m)=>n+pop(m),0),
    plain_dead_heads:state.old_word_live.filter(x=>!x).length,
    boundary_dead_heads:state.masks.filter(x=>!x).length,
    newly_whole_heads:newWhole.length,
    roots:roots.map(word=>{const i=id[encode(word)],m=i===undefined?ALL:state.masks[i];return{word,live_eighth_digits:Array.from({length:19},(_,x)=>x).filter(x=>m&(1<<x))};}),
    inverse_evaluations:0,unknown_rows:"OPEN_ALL19",
    qualification:"Computational necessary-state contraction only. Existing4194 filter requires actual clock membership; no Lean certificate or actual-head exclusion is claimed by this computation."};
  return{state,layers,summary,newWhole};
}
return{ALL,encode,decode,pop,outputMask,start,advance};
