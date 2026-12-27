function applyRepair(source, frames) {
  let result = source;
  for (const frame of frames) {
    if (result.split(frame.before).length !== 2) throw new Error("Nonunique source frame: " + frame.id);
    result = result.replace(frame.before, frame.after);
  }
  return result;
}
function invertRepair(source, frames) {
  let result = source;
  for (const frame of frames.slice().reverse()) {
    if (result.split(frame.after).length !== 2) throw new Error("Nonunique inverse frame: " + frame.id);
    result = result.replace(frame.after, frame.before);
  }
  return result;
}
