function applyChanges(value,ops,reverse=false){
 const q=JSON.parse(JSON.stringify(value));const work=reverse?ops.slice().reverse():ops;
 for(const o of work){if(o.kind==="prepend_records"){if(reverse)q.records=q.records.slice(o.prefix.length);else q.records=o.prefix.concat(q.records);continue;}
 const path=o.path.split(".");let p=q;for(const k of path.slice(0,-1))p=p[k];const k=path[path.length-1];
 if(reverse){if(o.before_exists)p[k]=o.before;else delete p[k];}else p[k]=o.after;
 }return q;
}
