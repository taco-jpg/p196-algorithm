return function reuseAudit(sources) {
 const keys = new Set(sources.fwd.join("\n").match(/\.node\s+(\d+)\s+0/g).map(x => +x.match(/\d+/)[0]));
 const p = sources.early.indexOf("private def earlyDigits");
 if (p < 0) throw Error("Original earlyDigits declaration not found");
 const start = sources.early.indexOf(":=", p)+2;
 const stop = sources.early.indexOf("\n\n", start);
 const digits = JSON.parse(sources.early.slice(start, stop).trim());
 if (digits.length !== 100 || keys.size !== 4194) throw Error("Existing table dimensions changed");
 const code = w => w.reduce((a,b)=>19*a+b,1);
 const head = (d,k) => Array.from({length:k},(_,i)=>d[i]+d[d.length-1-i]);
 return {schema:"p196-owner-nine-reuse-lookups-v1",source_only:true,
  rows:Array.from({length:9},(_,i)=>{const a=i+1,three=[a,9,9],five=[a,9,9,9,9];
   return {a,head:three,code:code(three),in_original4194:keys.has(code(three)),
    early_head_times:digits.flatMap((d,t)=>d.length>=3&&head(d,3).join(",")===three.join(",")?[t]:[]),
    early_five_times:digits.flatMap((d,t)=>d.length>=5&&head(d,5).join(",")===five.join(",")?[t]:[])};
  }),qualification:"Existing source-table lookup only; no new invariant, orbit, inverse or Lean execution."};
};