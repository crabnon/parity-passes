const count = document.querySelector("#count");
const tape = document.querySelector("#tape");
const example = document.querySelector("#example");
let complete = false;

function cell(text, style) {
  const node = document.createElement("span");
  node.className = style;
  node.textContent = text;
  tape.append(node);
}

function draw() {
  const pass = count.valueAsNumber;
  const visits = [];
  tape.replaceChildren();
  tape.style.setProperty("--passes", pass);
  for (let i = 1; i <= pass; i++) {
    const readC = i < pass || complete;
    cell("Pass " + i, "pass");
    cell("A", "cell");
    cell("B", "cell middle");
    cell("C", readC ? "cell" : "cell unread");
    visits.push(readC ? "ABC" : "AB");
  }
  const suffix = complete ? pass : pass - 1;
  cell("Reads", "pass");
  for (const n of [pass, pass, suffix]) cell(n, "total");
  document.querySelector("output").value = pass;
  document.querySelector("#order").textContent = visits.join(" · ");
  document.querySelector("#totals").textContent =
    `Reads of A, B and C: ${pass}, ${pass}, ${suffix}.`;
  example.textContent = complete ? "Stop at B" : "Read C";
  document.querySelector("#reading").textContent = complete
    ? "All three pieces have now been read equally often."
    : "A and B have each been read once more than C.";
}

count.addEventListener("input", draw);
example.addEventListener("click", () => {
  complete = !complete;
  draw();
});
document.querySelector("#reset").addEventListener("click", () => {
  count.value = count.defaultValue;
  complete = false;
  draw();
});
draw();
