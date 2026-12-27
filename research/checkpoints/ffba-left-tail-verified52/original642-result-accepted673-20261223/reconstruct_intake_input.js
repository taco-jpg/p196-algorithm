export function reconstructIntakeInput(partial, completeAuthorMap, keyOrder) {
  const input = Object.fromEntries(keyOrder.map(key => [key, key === "sources" ? completeAuthorMap.files : partial[key]]));
  return JSON.stringify(input, null, 2) + "\n";
}
