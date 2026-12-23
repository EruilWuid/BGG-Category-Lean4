import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import BGGBlueprint.Chapter0
import BGGBlueprint.Chapter1
import BGGBlueprint.Chapter2
import BGGBlueprint.Chapter3
import BGGBlueprint.Chapter4
import BGGBlueprint.Chapter5
import BGGBlueprint.Chapter6
import BGGBlueprint.Chapter7
import BGGBlueprint.AppendixA
import BGGBlueprint.AppendixB
import BGGBlueprint.AppendixC
import BGGBlueprint.AppendixD
import BGGBlueprint.AppendixE
import BGGBlueprint.AppendixF
import BGGBlueprint.AppendixG

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

#doc (Manual) "BGG Category O" =>
%%%
shortTitle := "BGG Category O"
%%%

An English mathematical companion and Lean formalization of Chapters 1–7 of James E. Humphreys's *Representations of Semisimple Lie Algebras in the BGG Category O*.

Start with {ref "book-1-3"}[the universal property of a Verma module] to see how a highest vector determines a map. Follow {ref "book-3-10"}[reciprocity] to read a projective filtration from simple multiplicities. Or begin at {ref "book-7-14"}[a single wall] and trace the prerequisites through the graph.

The chapter and section numbers are those of the book. Statement numbers belong to this edition. The appendices give auxiliary proofs, conventions, and a {ref "appendix-g"}[guide to the correspondence].

{include 0 BGGBlueprint.Chapter0}

# Part I. Highest Weight Modules
%%%
tag := "book-part-i"
number := false
file := "part-i"
%%%

The first three chapters construct the category and its standard and projective objects. Chapters 4 and 5 study submodules and multiplicities. Chapters 6 and 7 turn to resolutions, cohomology and translation. This edition ends at Section 7.16.

{include 1 BGGBlueprint.Chapter1}

{include 1 BGGBlueprint.Chapter2}

{include 1 BGGBlueprint.Chapter3}

{include 1 BGGBlueprint.Chapter4}

{include 1 BGGBlueprint.Chapter5}

{include 1 BGGBlueprint.Chapter6}

{include 1 BGGBlueprint.Chapter7}

{include 0 BGGBlueprint.AppendixA}

{include 0 BGGBlueprint.AppendixB}

{include 0 BGGBlueprint.AppendixC}

{include 0 BGGBlueprint.AppendixD}

{include 0 BGGBlueprint.AppendixE}

{include 0 BGGBlueprint.AppendixF}

{include 0 BGGBlueprint.AppendixG}

{blueprint_graph (pack := true)}

{blueprint_summary}
