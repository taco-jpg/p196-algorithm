export function joinFirstLowSeventh(saved) {
  const allowed = (a,h) => (a===0&&h===1)||(a===1&&h===1)||(a===4&&h===0)||(a===9&&h===0);
  return {
    status:"NECESSARY_SAME_FIVE_EDGES_FILTER_ONLY",
    coordinate:6,
    input_root:saved.root,
    original_paths:saved.results.length,
    input_extensions:saved.results.reduce((n,p)=>n+p.extensions.length,0),
    results:saved.results.map(p=>({
      pathIndex:p.pathIndex,
      chain:p.chain,
      before:p.extensions.length,
      extensions:p.extensions.filter(e=>allowed(e.values[5],e.inlets[5]))
    }))
  };
}

export function selectQFiveThree(filtered) {
  return filtered.results.map(p => ({
    ...p,
    extensions:p.extensions.filter(e => e.values[5]===1 && e.inlets[5]===1)
  }));
}
export function matchOriginalLowSeventhRows(e) {
  const [b,c,d,ee,f,q]=e.values.slice(6);
  const [bh7,ch7,dh7,eh7,fh7,qh7]=e.inlets.slice(6);
  const [ch6,dh6,eh6,fh6,qh6]=e.tailHigh6;
  const [d5,e5,f5,q5]=e.tailFifth;
  if(e.Q4!==1 || ch6!==1 || dh6!==0 || d5!==9 || e5!==9) return false;
  const low=q5===0&&f5===0&&eh6===0&&fh6===0&&ee===9&&f===9&&q===18&&
    dh7===0&&eh7===0&&fh7===0&&qh6===1&&
    ((b===2&&c===12&&d===4&&ch7===0)||(b===4&&c===14&&d===9&&ch7===1)||
     (b===9&&c===9&&d===9&&ch7===1));
  const high=q5===3&&f5===1&&eh6===1&&fh6===1&&b===4&&c===14&&d===8&&
    ee===18&&f===9&&q===9&&ch7===0&&dh7===1&&fh7===1&&qh6===0&&qh7===0;
  return low||high;
}
export function joinOriginalElevenEdgeData(saved) {
  return saved.results.map(p=>({
    pathIndex:p.pathIndex,chain:p.chain,before:p.extensions.length,
    extensions:p.extensions.map((e,index)=>({index,...e})).filter(matchOriginalLowSeventhRows)
  }));
}
