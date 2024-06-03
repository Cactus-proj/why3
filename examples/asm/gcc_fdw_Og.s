#@ use int.Int
#@ use mach.asm.X86

.text

.global f

f:
/*@ assume 
to_int rdi > 0 
*/
        movq    $0, %rax
.L2:
#@ invariant to_int rdi > 0
        addq    %rdi, %rax
#@ assert to_int rax >= to_int rdi
        subq    $1, %rdi
        jne     .L2
        ret

## main:   pushq   %rbx
##         xorq    %rax, %rax
##         popq    %rbx
##         ret

