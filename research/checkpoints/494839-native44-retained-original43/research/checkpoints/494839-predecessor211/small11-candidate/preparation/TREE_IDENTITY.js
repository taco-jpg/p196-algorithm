function gitTreeIdentity(entries, H) {
    function orderKey(row) { return H.utf8(row.path + (row.type === "tree" ? "/" : "")); }
    function compare(a,b) { const x=orderKey(a),y=orderKey(b);for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length; }
    const rows=entries.slice().sort(compare),parts=[];
    for(const row of rows) {
        if(!row.path || row.path.includes("/") || row.path.includes("\0") || !/^[a-f0-9]{40}$/.test(row.sha)) throw Error("invalid immediate tree entry");
        const mode=row.mode==="040000"?"40000":row.mode;
        if(!["40000","100644","100755","120000","160000"].includes(mode))throw Error("unsupported Git mode");
        const prefix=H.utf8(mode+" "+row.path+"\0"),sha=Array.from({length:20},(_,i)=>parseInt(row.sha.slice(2*i,2*i+2),16));
        parts.push(...prefix,...sha);
    }
    return {sha:H.sha1Bytes(H.utf8("tree "+parts.length+"\0").concat(parts)),bytes:parts.length,entries:rows};
}
