function compareSavedCanonicalRowText(savedSource,canonicalSource){
 const savedEdge=savedSource.slice(savedSource.indexOf("def edges :"),savedSource.indexOf("def terminalRows :"));
 const edgeBlocks=[...canonicalSource.matchAll(/def edges\d+ : List Edge := \[\n([\s\S]*?)\n\]/g)].map(m=>m[1]);
 const expectedEdge=edgeBlocks.join("\n").split("\n").map(l=>l.trim().replace(/,$/,"")).filter(Boolean).map(l=>l.replace(/^⟨state(\d+), (\d+), (\d+), state(\d+)⟩$/,"⟨$1, $4, $2, $3⟩")).join("\n");
 const actualEdge=savedEdge.slice(savedEdge.indexOf("[")+1,savedEdge.lastIndexOf("]")).split("\n").map(l=>l.trim().replace(/,$/,"")).filter(Boolean).join("\n");
 const savedTerminal=savedSource.slice(savedSource.indexOf("def terminalRows :"),savedSource.indexOf("private theorem initial_potential_checked"));
 const terminalBlocks=[...canonicalSource.matchAll(/def terminals\d+ : List TerminalRow := \[\n([\s\S]*?)\n\]/g)].map(m=>m[1]);
 const expectedTerminal=terminalBlocks.join("\n").split("\n").map(l=>l.trim().replace(/,$/,"").replace(/^⟨state(\d+),/,"⟨$1,")).filter(Boolean).join("\n");
 const actualTerminal=savedTerminal.slice(savedTerminal.indexOf("[")+1,savedTerminal.lastIndexOf("]")).split("\n").map(l=>l.trim().replace(/,$/,"")).filter(Boolean).join("\n");
 return {edge_row_text_exact:expectedEdge===actualEdge,terminal_row_text_exact:expectedTerminal===actualTerminal,canonical_edge_blocks:edgeBlocks.length,canonical_terminal_blocks:terminalBlocks.length};
}
